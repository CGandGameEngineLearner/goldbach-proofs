import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ProfiniteGroups

noncomputable section
namespace Liuxiv.TameFiniteKernelLifting

variable {T F : Type} [Group T] [Group F] [TopologicalSpace T] [TopologicalSpace F]
    [IsTopologicalGroup T] [IsTopologicalGroup F] [CompactSpace T] [T2Space T]
    [TotallyDisconnectedSpace T] [T2Space F] (p : ℕ) [Fact p.Prime]
    (d : T →* F) (s : F →* T) (φ : F)

private lemma coprime_inverse_pow {A : Type*} [CommGroup A] [Finite A] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p A) {m : ℕ} (hcop : p.Coprime m) :
    ∃ r : ℕ, ∀ a : A, (a ^ m) ^ r = a := by
  classical
  have hcard : ∃ k : ℕ, Nat.card A = p ^ k := hp.exists_card_eq
  rcases hcard with ⟨k, hk⟩
  have hcop_card : Nat.Coprime m (Nat.card A) := by
    rw [hk]
    exact (hcop.symm).pow_right k
  by_cases h1 : Nat.card A = 1
  · refine ⟨1, fun a => ?_⟩
    have : Subsingleton A := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim _ _
  · have hgt : 1 < Nat.card A := by
      have hpos : 0 < Nat.card A := Nat.card_pos
      omega
    have hu : IsUnit (m : ZMod (Nat.card A)) :=
      (ZMod.isUnit_iff_coprime m (Nat.card A)).mpr hcop_card
    let r : ℕ := ((hu.unit⁻¹ : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)).val
    refine ⟨r, fun a => ?_⟩
    have hmr : ((m * r : ℕ) : ZMod (Nat.card A)) = 1 := by
      dsimp only [r]
      have : NeZero (Nat.card A) := ⟨by omega⟩
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hu.mul_val_inv
    have hmod : m * r ≡ 1 [MOD Nat.card A] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hmr
    have hpow : a ^ (m * r) = a ^ 1 := by
      let : Fintype A := Fintype.ofFinite A
      have hord : orderOf a ∣ Nat.card A := by
        rw [Nat.card_eq_fintype_card]
        exact orderOf_dvd_card
      exact pow_eq_pow_iff_modEq.mpr (hmod.of_dvd hord)
    rw [← pow_mul, hpow, pow_one]

private lemma abelian_pgroup_split {Q E₀ B₀ : Type*} [Group Q] [Finite Q] [Group E₀] [Group B₀]
    {p : ℕ} [Fact p.Prime] (π₀ : E₀ →* B₀) (hπ₀ : Function.Surjective π₀)
    [Finite π₀.ker] [IsMulCommutative π₀.ker] (hp : IsPGroup p π₀.ker)
    (hcop : p.Coprime (Nat.card Q)) (g : Q →* B₀) :
    ∃ h : Q →* E₀, π₀.comp h = g := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : CommGroup π₀.ker := { mul_comm := IsMulCommutative.is_comm.comm }
  obtain ⟨r, hr⟩ := coprime_inverse_pow hp hcop
  choose σ hσ using fun q : Q => hπ₀ (g q)
  let c : Q → Q → π₀.ker := fun x y =>
    ⟨σ x * σ y * (σ (x * y))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hσ, hσ, hσ, map_mul, mul_inv_cancel]⟩
  let b : Q → π₀.ker := fun x => (∏ y : Q, c x y) ^ r
  have hcoc : ∀ x y z : Q,
      (c x y : E₀) * (c (x * y) z : E₀) =
        (σ x * (c y z : E₀) * (σ x)⁻¹) * (c x (y * z) : E₀) := by
    intro x y z
    dsimp only [c]
    group
  let conj : Q → π₀.ker →* π₀.ker := fun x =>
    { toFun := fun u => ⟨σ x * u.1 * (σ x)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp u.2, mul_one,
          mul_inv_cancel]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun u v => by apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
  have hcoc' : ∀ x y z : Q, c x y * c (x * y) z = conj x (c y z) * c x (y * z) := by
    intro x y z
    apply Subtype.ext
    exact hcoc x y z
  have hmul_b : ∀ x y : Q, c x y * b (x * y) = conj x (b y) * b x := by
    intro x y
    have hprod : ∏ z : Q, (c x y * c (x * y) z) = ∏ z : Q, (conj x (c y z) * c x (y * z)) :=
      Finset.prod_congr rfl fun z _ => hcoc' x y z
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Finset.prod_mul_distrib, ← map_prod] at hprod
    have hshift : ∏ z : Q, c x (y * z) = ∏ z : Q, c x z :=
      Equiv.prod_comp (Equiv.mulLeft y) (fun z => c x z)
    rw [hshift] at hprod
    have hrpow := congrArg (fun u : π₀.ker => u ^ r) hprod
    simp only [mul_pow, ← map_pow, hr] at hrpow
    exact hrpow
  let hfun : Q → E₀ := fun x => (b x : E₀)⁻¹ * σ x
  have hmul : ∀ x y : Q, hfun (x * y) = hfun x * hfun y := by
    intro x y
    have h1 : (σ x * σ y * (σ (x * y))⁻¹) * (b (x * y) : E₀) =
        (σ x * (b y : E₀) * (σ x)⁻¹) * (b x : E₀) := congrArg Subtype.val (hmul_b x y)
    dsimp only [hfun]
    have h2 : (b (x * y) : E₀)⁻¹ * (σ x * σ y * (σ (x * y))⁻¹)⁻¹ =
        (b x : E₀)⁻¹ * (σ x * (b y : E₀) * (σ x)⁻¹)⁻¹ := by
      have h3 := congrArg Inv.inv h1
      simpa only [mul_inv_rev] using h3
    calc (b (x * y) : E₀)⁻¹ * σ (x * y)
        = ((b (x * y) : E₀)⁻¹ * (σ x * σ y * (σ (x * y))⁻¹)⁻¹) * (σ x * σ y) := by group
      _ = ((b x : E₀)⁻¹ * (σ x * (b y : E₀) * (σ x)⁻¹)⁻¹) * (σ x * σ y) := by rw [h2]
      _ = (b x : E₀)⁻¹ * σ x * ((b y : E₀)⁻¹ * σ y) := by group
  refine ⟨MonoidHom.mk' hfun hmul, ?_⟩
  ext x
  change π₀ ((b x : E₀)⁻¹ * σ x) = g x
  rw [map_mul, map_inv, MonoidHom.mem_ker.mp (b x).2, inv_one, one_mul, hσ x]

private lemma abelian_pgroup_conj {Q E₀ B₀ : Type*} [Group Q] [Finite Q] [Group E₀] [Group B₀]
    {p : ℕ} [Fact p.Prime] (π₀ : E₀ →* B₀)
    [Finite π₀.ker] [IsMulCommutative π₀.ker] (hp : IsPGroup p π₀.ker)
    (hcop : p.Coprime (Nat.card Q)) (h₁ h₂ : Q →* E₀) (heq : π₀.comp h₁ = π₀.comp h₂) :
    ∃ z : π₀.ker, ∀ q : Q, (z : E₀) * h₁ q * (z : E₀)⁻¹ = h₂ q := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : CommGroup π₀.ker := { mul_comm := IsMulCommutative.is_comm.comm }
  obtain ⟨r, hr⟩ := coprime_inverse_pow hp hcop
  let a : Q → π₀.ker := fun q =>
    ⟨h₂ q * (h₁ q)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
        heq, mul_inv_cancel]⟩
  let conj : Q → π₀.ker →* π₀.ker := fun x =>
    { toFun := fun u => ⟨h₁ x * u.1 * (h₁ x)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp u.2, mul_one,
          mul_inv_cancel]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun u v => by apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
  have hlaw : ∀ x y : Q, a (x * y) = a x * conj x (a y) := by
    intro x y
    apply Subtype.ext
    simp only [a, conj, Subgroup.coe_mul, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul]
    group
  let z : π₀.ker := (∏ y : Q, a y) ^ r
  refine ⟨z, fun x => ?_⟩
  have hprod : ∏ y : Q, a (x * y) = ∏ y : Q, (a x * conj x (a y)) :=
    Finset.prod_congr rfl fun y _ => hlaw x y
  have hshift : ∏ y : Q, a (x * y) = ∏ y : Q, a y := Equiv.prod_comp (Equiv.mulLeft x) a
  rw [hshift, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← map_prod] at hprod
  have hrpow := congrArg (fun u : π₀.ker => u ^ r) hprod
  simp only [mul_pow, ← map_pow, hr] at hrpow
  have hval : (z : E₀) = (h₂ x * (h₁ x)⁻¹) * (h₁ x * (z : E₀) * (h₁ x)⁻¹) :=
    congrArg Subtype.val hrpow
  calc (z : E₀) * h₁ x * (z : E₀)⁻¹
      = (h₂ x * (h₁ x)⁻¹ * (h₁ x * (z : E₀) * (h₁ x)⁻¹)) * h₁ x * (z : E₀)⁻¹ := by rw [← hval]
    _ = h₂ x := by group

private lemma pgroup_split_and_conj {Q : Type*} [Group Q] [Finite Q]
    {p : ℕ} [Fact p.Prime] (hcop : p.Coprime (Nat.card Q)) :
    ∀ (n : ℕ) {E₀ B₀ : Type*} [Group E₀] [Group B₀] (π₀ : E₀ →* B₀),
      Function.Surjective π₀ → Finite π₀.ker → IsPGroup p π₀.ker → Nat.card π₀.ker ≤ n →
      (∀ g : Q →* B₀, ∃ h : Q →* E₀, π₀.comp h = g) ∧
      (∀ h₁ h₂ : Q →* E₀, π₀.comp h₁ = π₀.comp h₂ →
        ∃ z : π₀.ker, ∀ q : Q, (z : E₀) * h₁ q * (z : E₀)⁻¹ = h₂ q) := by
  intro n
  induction n with
  | zero =>
    intro E₀ B₀ _ _ π₀ _ hfin _ hle
    have hpos : 0 < Nat.card π₀.ker := Nat.card_pos
    omega
  | succ n ih =>
    intro E₀ B₀ _ _ π₀ hπ₀ hfin hp hle
    by_cases hbot : π₀.ker = ⊥
    · let e := MulEquiv.ofBijective π₀ ⟨π₀.ker_eq_bot_iff.mp hbot, hπ₀⟩
      refine ⟨fun g => ⟨e.symm.toMonoidHom.comp g, by ext q; exact e.apply_symm_apply (g q)⟩,
        fun h₁ h₂ heq => ⟨1, fun q => ?_⟩⟩
      simp only [OneMemClass.coe_one, one_mul, inv_one, mul_one]
      exact e.injective (congrArg (fun f : Q →* B₀ => f q) heq)
    · have : Nontrivial π₀.ker := by
        rw [Subgroup.nontrivial_iff_ne_bot]
        exact hbot
      have hcnt : Nontrivial (Subgroup.center π₀.ker) := hp.center_nontrivial
      let C : Subgroup E₀ := (Subgroup.center π₀.ker).map π₀.ker.subtype
      have hCle : C ≤ π₀.ker := by
        rintro _ ⟨u, _, rfl⟩
        exact u.2
      have hCnorm : C.Normal := by
        constructor
        rintro _ ⟨u, hu, rfl⟩ g
        have hgu : g * u.1 * g⁻¹ ∈ π₀.ker := π₀.normal_ker.conj_mem u.1 u.2 g
        refine ⟨⟨g * u.1 * g⁻¹, hgu⟩, ?_, rfl⟩
        change ⟨g * u.1 * g⁻¹, hgu⟩ ∈ Subgroup.center π₀.ker
        rw [Subgroup.mem_center_iff]
        intro v
        apply Subtype.ext
        have hgv : g⁻¹ * v.1 * g ∈ π₀.ker := by
          simpa only [inv_inv] using π₀.normal_ker.conj_mem v.1 v.2 g⁻¹
        have hc : (g⁻¹ * v.1 * g) * u.1 = u.1 * (g⁻¹ * v.1 * g) :=
          congrArg Subtype.val (Subgroup.mem_center_iff.mp hu ⟨g⁻¹ * v.1 * g, hgv⟩)
        calc v.1 * (g * u.1 * g⁻¹)
            = g * ((g⁻¹ * v.1 * g) * u.1) * g⁻¹ := by group
          _ = g * (u.1 * (g⁻¹ * v.1 * g)) * g⁻¹ := by rw [hc]
          _ = (g * u.1 * g⁻¹) * v.1 := by group
      have : C.Normal := hCnorm
      have hCcomm : IsMulCommutative C := by
        constructor
        constructor
        rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
        apply Subtype.ext
        exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hu v)).symm
      have hCfin : Finite C :=
        Finite.of_injective (fun x : C => (⟨x.1, hCle x.2⟩ : π₀.ker))
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : π₀.ker → E₀) h))
      have hCgt : 1 < Nat.card C := by
        have : Nontrivial C := by
          obtain ⟨a, b, hab⟩ := hcnt
          exact ⟨⟨a.1.1, a.1, a.2, rfl⟩, ⟨b.1.1, b.1, b.2, rfl⟩, fun h =>
            hab (Subtype.ext (Subtype.ext (congrArg (Subtype.val : C → E₀) h)))⟩
        exact Finite.one_lt_card
      let qC := QuotientGroup.mk' C
      let π₁ : E₀ ⧸ C →* B₀ := QuotientGroup.lift C π₀ hCle
      have hπ₁ : Function.Surjective π₁ := QuotientGroup.lift_surjective_of_surjective C π₀ hπ₀ hCle
      have hker₁ : π₁.ker = π₀.ker.map qC := QuotientGroup.ker_lift C π₀ hCle
      have : Finite π₁.ker := by
        rw [hker₁]
        exact Finite.of_surjective (fun x : π₀.ker => (⟨qC x.1, x.1, x.2, rfl⟩ : π₀.ker.map qC))
          (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
      have hp₁ : IsPGroup p π₁.ker := by
        rw [hker₁]
        exact hp.map qC
      have hcard_lt : Nat.card π₁.ker < Nat.card π₀.ker := by
        let φC : π₀.ker →* π₁.ker :=
          { toFun := fun x => ⟨qC x.1, hker₁ ▸ ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one qC)
            map_mul' := fun x y => Subtype.ext (map_mul qC x.1 y.1) }
        have hφ_surj : Function.Surjective φC := by
          rintro ⟨y, hy⟩
          rw [hker₁] at hy
          rcases hy with ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
        have hφ_ker : Nat.card φC.ker = Nat.card C := by
          let eK : φC.ker ≃ C :=
            { toFun := fun x => ⟨x.1.1, by
                have h1 : qC x.1.1 = 1 := congrArg Subtype.val x.2
                exact (QuotientGroup.eq_one_iff x.1.1).mp h1⟩
              invFun := fun y => ⟨⟨y.1, hCle y.2⟩,
                Subtype.ext ((QuotientGroup.eq_one_iff y.1).mpr y.2)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Nat.card_congr eK
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φC.ker
        have hqeq : Nat.card (π₀.ker ⧸ φC.ker) = Nat.card π₁.ker :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φC hφ_surj).toEquiv
        rw [hqeq, hφ_ker] at hmul
        have hpos₁ : 0 < Nat.card π₁.ker := Nat.card_pos
        nlinarith
      have hle₁ : Nat.card π₁.ker ≤ n := Nat.le_of_lt_succ (hcard_lt.trans_le hle)
      have ⟨hsplit₁, hconj₁⟩ := ih π₁ hπ₁ inferInstance hp₁ hle₁
      have hqC_ker : qC.ker = C := QuotientGroup.ker_mk' C
      have : Finite qC.ker := by rw [hqC_ker]; exact hCfin
      have : IsMulCommutative qC.ker := by rw [hqC_ker]; exact hCcomm
      have hpC : IsPGroup p qC.ker := hp.to_le (hqC_ker.le.trans hCle)
      constructor
      · intro g
        obtain ⟨h₁, hh₁⟩ := hsplit₁ g
        obtain ⟨h, hh⟩ := abelian_pgroup_split qC (QuotientGroup.mk'_surjective C) hpC hcop h₁
        refine ⟨h, ?_⟩
        ext x
        have h1 := congrArg (fun f : Q →* E₀ ⧸ C => π₁ (f x)) hh
        exact h1.trans (congrArg (fun f : Q →* B₀ => f x) hh₁)
      · intro h₁ h₂ heq
        have heq₁ : π₁.comp (qC.comp h₁) = π₁.comp (qC.comp h₂) := by
          ext x
          exact congrArg (fun f : Q →* B₀ => f x) heq
        obtain ⟨z₁, hz₁⟩ := hconj₁ (qC.comp h₁) (qC.comp h₂) heq₁
        obtain ⟨e₁, he₁⟩ := QuotientGroup.mk'_surjective C z₁.1
        have he₁_ker : e₁ ∈ π₀.ker := by
          have h1 : π₁ (qC e₁) = 1 := by rw [he₁]; exact z₁.2
          exact h1
        let h₁' : Q →* E₀ :=
          { toFun := fun q => e₁ * h₁ q * e₁⁻¹
            map_one' := by simp
            map_mul' := fun x y => by rw [map_mul]; group }
        have hqeq : qC.comp h₁' = qC.comp h₂ := by
          ext q
          change qC (e₁ * h₁ q * e₁⁻¹) = qC (h₂ q)
          rw [map_mul, map_mul, map_inv, he₁]
          exact hz₁ q
        obtain ⟨z₂, hz₂⟩ := abelian_pgroup_conj qC hpC hcop h₁' h₂ hqeq
        have hz₂_C : (z₂ : E₀) ∈ C := (SetLike.ext_iff.mp hqC_ker z₂.1).mp z₂.2
        have hz₂_ker : (z₂ : E₀) ∈ π₀.ker := hCle hz₂_C
        refine ⟨⟨(z₂ : E₀) * e₁, π₀.ker.mul_mem hz₂_ker he₁_ker⟩, fun q => ?_⟩
        have h2 := hz₂ q
        dsimp only [h₁'] at h2
        calc ((z₂ : E₀) * e₁) * h₁ q * ((z₂ : E₀) * e₁)⁻¹
            = (z₂ : E₀) * (e₁ * h₁ q * e₁⁻¹) * (z₂ : E₀)⁻¹ := by group
          _ = h₂ q := h2

private lemma discrete_quotient_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) :
    DiscreteTopology (G ⧸ N) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro q
  refine Quotient.inductionOn' q fun y => ?_
  rw [isOpen_coinduced]
  have heq : (QuotientGroup.mk : G → G ⧸ N) ⁻¹' {(y : G ⧸ N)} =
      (fun t => y * t) '' (N : Set G) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro hx
      have h1 : y⁻¹ * x ∈ N := QuotientGroup.eq.mp hx.symm
      exact ⟨y⁻¹ * x, h1, by group⟩
    · rintro ⟨n, hn, rfl⟩
      exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hn)
  change IsOpen ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' {(y : G ⧸ N)})
  rw [heq]
  exact (Homeomorph.mulLeft y).isOpenMap _ hN

theorem lift (cd : Continuous d) (cs : Continuous s) (splitMap : ∀ x, d (s x) = x)
    (gen : DenseRange (fun n : ℤ => φ ^ n))
    (residues : ∀ n : ℕ+, ∃ r : F →* Multiplicative (ZMod n),
      IsLocallyConstant r ∧ r φ = Multiplicative.ofAdd (1 : ZMod n))
    (tame : ∀ U : Subgroup d.ker, U.Normal → IsOpen (U : Set d.ker) → p.Coprime U.index)
    {E B : Type} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [IsTopologicalGroup B] [T2Space E] [T2Space B]
    [CompactSpace E] [TotallyDisconnectedSpace E]
    (π : E →* B) (onto : Function.Surjective π) (cp : Continuous π)
    (fin : Finite π.ker) (wild : IsPGroup p π.ker)
    (f : T →* B) (cf : Continuous f) :
    (∃ η : T →* E, Continuous η ∧ π.comp η = f) ∧
    ∀ h : d.ker →* E, Continuous h → π.comp h = f.comp d.ker.subtype →
      ∃ η : T →* E, Continuous η ∧ π.comp η = f ∧ η.comp d.ker.subtype = h := by
  classical
  have _ : True :=
    (fun (_ : IsTopologicalGroup T) (_ : IsTopologicalGroup F) (_ : CompactSpace T)
      (_ : T2Space T) (_ : TotallyDisconnectedSpace T) (_ : T2Space F) (_ : Fact p.Prime) =>
      trivial)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance
  -- Step 1: Separate π.ker by an open normal subgroup N ≤ E
  obtain ⟨N, hNnorm, hNopen, hNavoid⟩ := WL.avoid_finite (π.ker : Set E) (Set.toFinite _)
  have : N.Normal := hNnorm
  let E₀ := E ⧸ N
  have : Finite E₀ := WL.finite_quotient N hNopen
  have : DiscreteTopology E₀ := discrete_quotient_of_isOpen N hNopen
  let qN := QuotientGroup.mk' N
  let M : Subgroup B := N.map π
  have hMnorm : M.Normal := by
    constructor
    rintro _ ⟨n, hn, rfl⟩ b
    obtain ⟨e, rfl⟩ := onto b
    exact ⟨e * n * e⁻¹, hNnorm.conj_mem n hn e, by rw [map_mul, map_mul, map_inv]⟩
  have : M.Normal := hMnorm
  let B₀ := B ⧸ M
  let qM := QuotientGroup.mk' M
  let π₀ : E₀ →* B₀ := QuotientGroup.map N M π (fun _ hx => ⟨_, hx, rfl⟩)
  have hπ₀_surj : Function.Surjective π₀ := by
    intro b
    refine Quotient.inductionOn' b fun y => ?_
    obtain ⟨e, rfl⟩ := onto y
    exact ⟨qN e, rfl⟩
  let hker_iso_hom : π.ker →* π₀.ker :=
    { toFun := fun k => ⟨qN k.1, by
        rw [MonoidHom.mem_ker]
        change qM (π k.1) = 1
        rw [MonoidHom.mem_ker.mp k.2, map_one]⟩
      map_one' := Subtype.ext (map_one qN)
      map_mul' := fun a b => Subtype.ext (map_mul qN a.1 b.1) }
  have hker_bij : Function.Bijective hker_iso_hom := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hq : qN (a.1 * b.1⁻¹) = 1 := by
        have hqab : qN a.1 = qN b.1 := congrArg Subtype.val hab
        rw [map_mul, map_inv, hqab, mul_inv_cancel]
      rw [QuotientGroup.mk'_apply] at hq
      have hmN : a.1 * b.1⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp hq
      have h1 : a.1 * b.1⁻¹ = 1 := hNavoid _ (π.ker.mul_mem a.2 (π.ker.inv_mem b.2)) hmN
      exact mul_inv_eq_one.mp h1
    · rintro ⟨u, hu⟩
      obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective N u
      have hπe : π e ∈ M := by
        have h1 : qM (π e) = 1 := hu
        rw [QuotientGroup.mk'_apply] at h1
        exact (QuotientGroup.eq_one_iff (π e)).mp h1
      rcases hπe with ⟨n, hnN, hne⟩
      refine ⟨⟨n⁻¹ * e, by rw [MonoidHom.mem_ker, map_mul, map_inv, hne, inv_mul_cancel]⟩, ?_⟩
      apply Subtype.ext
      change qN (n⁻¹ * e) = qN e
      rw [map_mul, map_inv, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hnN,
        inv_one, one_mul]
  have hp₀ : IsPGroup p π₀.ker := by
    intro u
    obtain ⟨a, ha⟩ := hker_bij.2 u
    obtain ⟨k, hk⟩ := wild a
    exact ⟨k, by rw [← ha, ← map_pow, hk, map_one]⟩
  -- Step 2: M is open in B, so B₀ is discrete, and Φ = (qN, π) : E → E₀ × B is a closed embedding
  have hMopen : IsOpen (M : Set B) := by
    have hNclosed : IsClosed (N : Set E) := Subgroup.isClosed_of_isOpen N hNopen
    have hNcomp : IsCompact (N : Set E) := hNclosed.isCompact
    have hMcomp : IsCompact (M : Set B) := hNcomp.image cp
    have hMclosed : IsClosed (M : Set B) := hMcomp.isClosed
    have : Finite B₀ := Finite.of_surjective π₀ hπ₀_surj
    have : M.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex M hMclosed
  have : DiscreteTopology B₀ := discrete_quotient_of_isOpen M hMopen
  have hqM_cont : Continuous qM := continuous_quot_mk
  have hqN_cont : Continuous qN := continuous_quot_mk
  let Φ : E →* E₀ × B := MonoidHom.prod qN π
  have hΦ_cont : Continuous Φ := hqN_cont.prodMk cp
  have hΦ_inj : Function.Injective Φ := by
    intro e₁ e₂ h
    have hq : qN (e₁ * e₂⁻¹) = 1 := by
      have h1 : qN e₁ = qN e₂ := congrArg Prod.fst h
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    rw [QuotientGroup.mk'_apply] at hq
    have hp_eq : π (e₁ * e₂⁻¹) = 1 := by
      have h2 : π e₁ = π e₂ := congrArg Prod.snd h
      rw [map_mul, map_inv, h2, mul_inv_cancel]
    have h1 : e₁ * e₂⁻¹ = 1 := hNavoid _ hp_eq ((QuotientGroup.eq_one_iff _).mp hq)
    exact mul_inv_eq_one.mp h1
  have hΦ_emb : Topology.IsClosedEmbedding Φ := hΦ_cont.isClosedEmbedding hΦ_inj
  have hΦ_range : ∀ (q : E₀) (b : B), π₀ q = qM b → ∃ e : E, Φ e = (q, b) := by
    intro q b hqb
    obtain ⟨e₁, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hdiff : π e₁ * b⁻¹ ∈ M := by
      have h1 : qM (π e₁ * b⁻¹) = 1 := by
        rw [map_mul, map_inv]
        change π₀ (qN e₁) * (qM b)⁻¹ = 1
        rw [hqb, mul_inv_cancel]
      rw [QuotientGroup.mk'_apply] at h1
      exact (QuotientGroup.eq_one_iff _).mp h1
    rcases hdiff with ⟨n, hnN, hne⟩
    refine ⟨n⁻¹ * e₁, Prod.ext ?_ ?_⟩
    · change qN (n⁻¹ * e₁) = qN e₁
      rw [map_mul, map_inv, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hnN,
        inv_one, one_mul]
    · change π (n⁻¹ * e₁) = b
      rw [map_mul, map_inv, hne]
      group
  have hrecover : ∀ (η₀ : T →* E₀), Continuous η₀ → π₀.comp η₀ = qM.comp f →
      ∃ η : T →* E, Continuous η ∧ π.comp η = f ∧ qN.comp η = η₀ := by
    intro η₀ hη₀_cont hη₀_proj
    choose ηfun hηfun using fun t => hΦ_range (η₀ t) (f t) (congrArg (fun g : T →* B₀ => g t) hη₀_proj)
    have hη_mul : ∀ t₁ t₂ : T, ηfun (t₁ * t₂) = ηfun t₁ * ηfun t₂ := by
      intro t₁ t₂
      apply hΦ_inj
      rw [map_mul, hηfun, hηfun, hηfun, Prod.mk_mul_mk, map_mul, map_mul]
    let η : T →* E := MonoidHom.mk' ηfun hη_mul
    have hη_cont : Continuous η := by
      rw [hΦ_emb.isInducing.continuous_iff]
      have heq : (Φ ∘ η) = fun t => (η₀ t, f t) := funext fun t => hηfun t
      rw [heq]
      exact hη₀_cont.prodMk cf
    refine ⟨η, hη_cont, ?_, ?_⟩
    · ext t; exact congrArg Prod.snd (hηfun t)
    · ext t; exact congrArg Prod.fst (hηfun t)
  -- Step 3: Core finite lifting on E₀ → B₀
  let f₀ : T →* B₀ := qM.comp f
  have hf₀_cont : Continuous f₀ := hqM_cont.comp cf
  have hfinite_extend : ∀ (h₀ : d.ker →* E₀), Continuous h₀ →
      π₀.comp h₀ = f₀.comp d.ker.subtype →
      ∃ η₀ : T →* E₀, Continuous η₀ ∧ π₀.comp η₀ = f₀ ∧ η₀.comp d.ker.subtype = h₀ := by
    intro h₀ hh₀_cont hh₀_proj
    let conjφ : d.ker →* d.ker :=
      { toFun := fun x => ⟨s φ * x.1 * (s φ)⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.2, mul_one,
            mul_inv_cancel]⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun x y => by apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
    have hconjφ_cont : Continuous conjφ :=
      (((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _
    have hker1_open : IsOpen (h₀.ker : Set d.ker) :=
      (isOpen_discrete ({1} : Set E₀)).preimage hh₀_cont
    have hker2_open : IsOpen ((h₀.comp conjφ).ker : Set d.ker) :=
      (isOpen_discrete ({1} : Set E₀)).preimage (hh₀_cont.comp hconjφ_cont)
    let U : Subgroup d.ker := h₀.ker ⊓ (h₀.comp conjφ).ker
    have hUnorm : U.Normal := by
      constructor
      rintro x ⟨h1, h2⟩ g
      exact ⟨h₀.normal_ker.conj_mem x h1 g, (h₀.comp conjφ).normal_ker.conj_mem x h2 g⟩
    have hUopen : IsOpen (U : Set d.ker) := hker1_open.inter hker2_open
    have hUcop : p.Coprime U.index := tame U hUnorm hUopen
    have hKcomp : CompactSpace d.ker := by
      have hKcl : IsClosed (d.ker : Set T) := isClosed_singleton.preimage cd
      exact isCompact_iff_compactSpace.mp hKcl.isCompact
    have : U.Normal := hUnorm
    have : Finite (d.ker ⧸ U) := WL.finite_quotient U hUopen
    have hQcop : p.Coprime (Nat.card (d.ker ⧸ U)) := hUcop
    obtain ⟨e₀, he₀⟩ := hπ₀_surj (f₀ (s φ))
    let h₁ : d.ker ⧸ U →* E₀ :=
      QuotientGroup.lift U
        { toFun := fun x => e₀ * h₀ x * e₀⁻¹
          map_one' := by simp
          map_mul' := fun x y => by rw [map_mul]; group }
        (fun x hx => by
          change e₀ * h₀ x * e₀⁻¹ = 1
          rw [MonoidHom.mem_ker.mp hx.1, mul_one, mul_inv_cancel])
    let h₂ : d.ker ⧸ U →* E₀ :=
      QuotientGroup.lift U (h₀.comp conjφ) (fun x hx => hx.2)
    have hproj_eq : π₀.comp h₁ = π₀.comp h₂ := by
      ext x
      change π₀ (e₀ * h₀ x * e₀⁻¹) = π₀ (h₀ (conjφ x))
      rw [map_mul, map_mul, map_inv, he₀,
        show π₀ (h₀ x) = f₀ x.1 from congrArg (fun g : d.ker →* B₀ => g x) hh₀_proj,
        show π₀ (h₀ (conjφ x)) = f₀ (conjφ x).1 from
          congrArg (fun g : d.ker →* B₀ => g (conjφ x)) hh₀_proj]
      change f₀ (s φ) * f₀ x.1 * (f₀ (s φ))⁻¹ = f₀ (s φ * x.1 * (s φ)⁻¹)
      rw [map_mul, map_mul, map_inv]
    obtain ⟨z, hz⟩ := (pgroup_split_and_conj hQcop (Nat.card π₀.ker) π₀ hπ₀_surj
      inferInstance hp₀ le_rfl).2 h₁ h₂ hproj_eq
    let e : E₀ := (z : E₀) * e₀
    have hπe : π₀ e = f₀ (s φ) := by
      dsimp only [e]
      rw [map_mul, MonoidHom.mem_ker.mp z.2, one_mul, he₀]
    have hconje : ∀ x : d.ker, e * h₀ x * e⁻¹ = h₀ (conjφ x) := by
      intro x
      have h1 : (z : E₀) * (e₀ * h₀ x * e₀⁻¹) * (z : E₀)⁻¹ = h₀ (conjφ x) :=
        hz (QuotientGroup.mk' U x)
      dsimp only [e]
      calc ((z : E₀) * e₀) * h₀ x * ((z : E₀) * e₀)⁻¹
          = (z : E₀) * (e₀ * h₀ x * e₀⁻¹) * (z : E₀)⁻¹ := by group
        _ = h₀ (conjφ x) := h1
    have hord_pos : 0 < orderOf e := orderOf_pos e
    let n : ℕ+ := ⟨orderOf e, hord_pos⟩
    obtain ⟨r, hr_lc, hr_φ⟩ := residues n
    let powHom : Multiplicative (ZMod n) →* E₀ :=
      { toFun := fun u => e ^ (Multiplicative.toAdd u).val
        map_one' := by simp
        map_mul' := fun a b => by
          have : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
          rw [toAdd_mul, ZMod.val_add, ← pow_add]
          exact pow_eq_pow_iff_modEq.mpr (Nat.mod_modEq _ (orderOf e)) }
    let ψ : F →* E₀ := powHom.comp r
    have hψ_cont : Continuous ψ := (hr_lc.comp powHom).continuous
    have hψ_φ : ψ φ = e := by
      change powHom (r φ) = e
      rw [hr_φ]
      change e ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod n))).val = e
      rw [toAdd_ofAdd]
      by_cases h1 : (n : ℕ) = 1
      · have he1 : e = 1 := orderOf_eq_one_iff.mp h1
        rw [he1, one_pow]
      · have hgt : 1 < (n : ℕ) := by have := n.pos; omega
        have : Fact (1 < (n : ℕ)) := ⟨hgt⟩
        rw [ZMod.val_one, pow_one]
    have hπ₀_cont : Continuous π₀ := continuous_of_discreteTopology
    have hψ_proj : π₀.comp ψ = f₀.comp s := by
      ext y
      have heq_on : ∀ m : ℤ, π₀ (ψ (φ ^ m)) = f₀ (s (φ ^ m)) := fun m => by
        rw [map_zpow, map_zpow, map_zpow, map_zpow, hψ_φ, hπe]
      have hcl : IsClosed {y : F | π₀ (ψ y) = f₀ (s y)} :=
        isClosed_eq (hπ₀_cont.comp hψ_cont) (hf₀_cont.comp cs)
      have hsub : Set.range (fun m : ℤ => φ ^ m) ⊆ {y : F | π₀ (ψ y) = f₀ (s y)} := by
        rintro _ ⟨m, rfl⟩
        exact heq_on m
      exact hcl.closure_subset_iff.mpr hsub (gen y)
    have hψ_conj : ∀ (y : F) (x : d.ker),
        ψ y * h₀ x * (ψ y)⁻¹ =
          h₀ ⟨s y * x.1 * (s y)⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.2,
              mul_one, mul_inv_cancel]⟩ := by
      intro y x
      have hpow_nat : ∀ (m : ℕ) (x : d.ker),
          ψ (φ ^ m) * h₀ x * (ψ (φ ^ m))⁻¹ =
            h₀ ⟨s (φ ^ m) * x.1 * (s (φ ^ m))⁻¹, by
              rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.2,
                mul_one, mul_inv_cancel]⟩ := by
        intro m
        induction m with
        | zero => intro x; simp
        | succ m ih =>
          intro x
          rw [pow_succ', map_mul, map_mul, hψ_φ]
          have h1 := ih x
          rw [show (e * ψ (φ ^ m)) * h₀ x * (e * ψ (φ ^ m))⁻¹ =
              e * (ψ (φ ^ m) * h₀ x * (ψ (φ ^ m))⁻¹) * e⁻¹ by group, h1, hconje]
          congr 1
          apply Subtype.ext
          change s φ * (s (φ ^ m) * x.1 * (s (φ ^ m))⁻¹) * (s φ)⁻¹ =
            s φ * s (φ ^ m) * x.1 * (s φ * s (φ ^ m))⁻¹
          group
      have hpow_int : ∀ (m : ℤ) (x : d.ker),
          ψ (φ ^ m) * h₀ x * (ψ (φ ^ m))⁻¹ =
            h₀ ⟨s (φ ^ m) * x.1 * (s (φ ^ m))⁻¹, by
              rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.2,
                mul_one, mul_inv_cancel]⟩ := by
        intro m x
        rcases m with m | m
        · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow_nat m x
        · have hneg : φ ^ Int.negSucc m = (φ ^ (m + 1))⁻¹ := zpow_negSucc φ m
          let x' : d.ker := ⟨s (φ ^ (m + 1))⁻¹ * x.1 * (s (φ ^ (m + 1))⁻¹)⁻¹, by
            simp [MonoidHom.mem_ker.mp x.2]⟩
          have h1 := hpow_nat (m + 1) x'
          have hx' : (⟨s (φ ^ (m + 1)) * x'.1 * (s (φ ^ (m + 1)))⁻¹, by
              rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x'.2,
                mul_one, mul_inv_cancel]⟩ : d.ker) = x := by
            apply Subtype.ext
            change s (φ ^ (m + 1)) * (s (φ ^ (m + 1))⁻¹ * x.1 * (s (φ ^ (m + 1))⁻¹)⁻¹) *
              (s (φ ^ (m + 1)))⁻¹ = x.1
            rw [map_inv]
            group
          rw [hx'] at h1
          have hinv_eq : ψ (φ ^ Int.negSucc m) = (ψ (φ ^ (m + 1)))⁻¹ := by
            rw [hneg, map_inv]
          rw [hinv_eq]
          have hgoal : h₀ ⟨s (φ ^ Int.negSucc m) * x.1 * (s (φ ^ Int.negSucc m))⁻¹, by
              rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.2,
                mul_one, mul_inv_cancel]⟩ = h₀ x' := by
            congr 1
            apply Subtype.ext
            change s (φ ^ Int.negSucc m) * x.1 * (s (φ ^ Int.negSucc m))⁻¹ =
              s (φ ^ (m + 1))⁻¹ * x.1 * (s (φ ^ (m + 1))⁻¹)⁻¹
            rw [hneg]
          rw [hgoal]
          calc (ψ (φ ^ (m + 1)))⁻¹ * h₀ x * ((ψ (φ ^ (m + 1)))⁻¹)⁻¹
              = (ψ (φ ^ (m + 1)))⁻¹ * (ψ (φ ^ (m + 1)) * h₀ x' * (ψ (φ ^ (m + 1)))⁻¹) *
                  ((ψ (φ ^ (m + 1)))⁻¹)⁻¹ := by rw [← h1]
            _ = h₀ x' := by group
      have hcont_lhs : Continuous (fun y : F => ψ y * h₀ x * (ψ y)⁻¹) :=
        (hψ_cont.mul continuous_const).mul hψ_cont.inv
      have hcont_rhs : Continuous (fun y : F =>
          h₀ ⟨s y * x.1 * (s y)⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.2,
              mul_one, mul_inv_cancel]⟩) :=
        hh₀_cont.comp (((cs.mul continuous_const).mul cs.inv).subtype_mk _)
      let S : Set F := {y : F | ψ y * h₀ x * (ψ y)⁻¹ =
          h₀ ⟨s y * x.1 * (s y)⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.2,
              mul_one, mul_inv_cancel]⟩}
      have hcl : IsClosed S :=
        isClosed_eq hcont_lhs hcont_rhs
      have hsub : Set.range (fun m : ℤ => φ ^ m) ⊆ S := by
        rintro _ ⟨m, rfl⟩
        exact hpow_int m x
      exact hcl.closure_subset_iff.mpr hsub (gen y)
    let kerPart : T → d.ker := fun t =>
      ⟨t * (s (d t))⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, splitMap, mul_inv_cancel]⟩
    have hkerPart_cont : Continuous kerPart :=
      (continuous_id.mul (cs.comp cd).inv).subtype_mk _
    let η₀fun : T → E₀ := fun t => h₀ (kerPart t) * ψ (d t)
    have hη₀_mul : ∀ t₁ t₂ : T, η₀fun (t₁ * t₂) = η₀fun t₁ * η₀fun t₂ := by
      intro t₁ t₂
      dsimp only [η₀fun]
      have hdecomp : kerPart (t₁ * t₂) =
          kerPart t₁ * ⟨s (d t₁) * (kerPart t₂).1 * (s (d t₁))⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp (kerPart t₂).2,
              mul_one, mul_inv_cancel]⟩ := by
        apply Subtype.ext
        change t₁ * t₂ * (s (d (t₁ * t₂)))⁻¹ =
          (t₁ * (s (d t₁))⁻¹) * (s (d t₁) * (t₂ * (s (d t₂))⁻¹) * (s (d t₁))⁻¹)
        rw [map_mul, map_mul, mul_inv_rev]
        group
      rw [hdecomp, map_mul, ← hψ_conj (d t₁) (kerPart t₂), map_mul, map_mul]
      group
    let η₀ : T →* E₀ := MonoidHom.mk' η₀fun hη₀_mul
    refine ⟨η₀, (hh₀_cont.comp hkerPart_cont).mul (hψ_cont.comp cd), ?_, ?_⟩
    · ext t
      change π₀ (h₀ (kerPart t) * ψ (d t)) = f₀ t
      rw [map_mul,
        show π₀ (h₀ (kerPart t)) = f₀ (kerPart t).1 from
          congrArg (fun g : d.ker →* B₀ => g (kerPart t)) hh₀_proj,
        show π₀ (ψ (d t)) = f₀ (s (d t)) from
          congrArg (fun g : F →* B₀ => g (d t)) hψ_proj,
        ← map_mul]
      congr 1
      dsimp only [kerPart]
      group
    · ext x
      change h₀ (kerPart x.1) * ψ (d x.1) = h₀ x
      have hdx : d x.1 = 1 := x.2
      rw [hdx, map_one, mul_one]
      congr 1
      apply Subtype.ext
      dsimp only [kerPart]
      rw [hdx, map_one, inv_one, mul_one]
  -- Step 4: Part 2 and Part 1
  have hpart2 : ∀ h : d.ker →* E, Continuous h → π.comp h = f.comp d.ker.subtype →
      ∃ η : T →* E, Continuous η ∧ π.comp η = f ∧ η.comp d.ker.subtype = h := by
    intro h hh_cont hh_proj
    let h₀ : d.ker →* E₀ := qN.comp h
    have hh₀_cont : Continuous h₀ := hqN_cont.comp hh_cont
    have hh₀_proj : π₀.comp h₀ = f₀.comp d.ker.subtype := by
      ext x
      change qM (π (h x)) = qM (f x.1)
      rw [show π (h x) = f x.1 from congrArg (fun g : d.ker →* B => g x) hh_proj]
    obtain ⟨η₀, hη₀_cont, hη₀_proj, hη₀_h⟩ := hfinite_extend h₀ hh₀_cont hh₀_proj
    obtain ⟨η, hη_cont, hη_π, hη_qN⟩ := hrecover η₀ hη₀_cont hη₀_proj
    refine ⟨η, hη_cont, hη_π, ?_⟩
    ext x
    apply hΦ_inj
    refine Prod.ext ?_ ?_
    · change qN (η x.1) = qN (h x)
      rw [show qN (η x.1) = η₀ x.1 from congrArg (fun g : T →* E₀ => g x.1) hη_qN]
      exact congrArg (fun g : d.ker →* E₀ => g x) hη₀_h
    · change π (η x.1) = π (h x)
      rw [show π (η x.1) = f x.1 from congrArg (fun g : T →* B => g x.1) hη_π,
        show π (h x) = f x.1 from congrArg (fun g : d.ker →* B => g x) hh_proj]
  refine ⟨?_, hpart2⟩
  let fK : d.ker →* B₀ := f₀.comp d.ker.subtype
  have hfK_open : IsOpen (fK.ker : Set d.ker) :=
    (isOpen_discrete ({1} : Set B₀)).preimage (hf₀_cont.comp continuous_subtype_val)
  have hKcomp : CompactSpace d.ker := by
    have hKcl : IsClosed (d.ker : Set T) := isClosed_singleton.preimage cd
    exact isCompact_iff_compactSpace.mp hKcl.isCompact
  have : Finite (d.ker ⧸ fK.ker) := WL.finite_quotient fK.ker hfK_open
  have hQcop : p.Coprime (Nat.card (d.ker ⧸ fK.ker)) := tame fK.ker fK.normal_ker hfK_open
  let fK_bar : d.ker ⧸ fK.ker →* B₀ := QuotientGroup.lift fK.ker fK (fun _ hx => hx)
  obtain ⟨h₀_bar, hh₀_bar⟩ := (pgroup_split_and_conj hQcop (Nat.card π₀.ker) π₀ hπ₀_surj
    inferInstance hp₀ le_rfl).1 fK_bar
  let h₀ : d.ker →* E₀ := h₀_bar.comp (QuotientGroup.mk' fK.ker)
  have hh₀_cont : Continuous h₀ := by
    have hopen : IsOpen (h₀.ker : Set d.ker) :=
      Subgroup.isOpen_mono (fun x hx => by
        rw [MonoidHom.mem_ker]
        change h₀_bar (QuotientGroup.mk' fK.ker x) = 1
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx, map_one]) hfK_open
    exact ((WL.locally_constant_iff_open_ker h₀).mpr hopen).continuous
  have hh₀_proj : π₀.comp h₀ = f₀.comp d.ker.subtype := by
    ext x
    exact congrArg (fun g : d.ker ⧸ fK.ker →* B₀ => g (QuotientGroup.mk' fK.ker x)) hh₀_bar
  obtain ⟨η₀, hη₀_cont, hη₀_proj, _⟩ := hfinite_extend h₀ hh₀_cont hh₀_proj
  obtain ⟨η, hη_cont, hη_π, _⟩ := hrecover η₀ hη₀_cont hη₀_proj
  exact ⟨η, hη_cont, hη_π⟩

end Liuxiv.TameFiniteKernelLifting
