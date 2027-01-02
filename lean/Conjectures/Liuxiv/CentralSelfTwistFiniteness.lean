import Mathlib.Topology.Algebra.Group.Units
import Conjectures.Liuxiv.AbelianCharacterDescent
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace Liuxiv.CentralSelfTwistFiniteness

variable {Γ E A X k : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group E] [TopologicalSpace E] [T1Space E] [TopologicalSpace.NoetherianSpace E]
    [CommGroup A] [Field k] [TopologicalSpace k] [T2Space k]
    [IsAlgClosed k] [CharZero k] {r : ℕ}

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace k] [T2Space k]
  [IsAlgClosed k] [CharZero k] in
private lemma z_one {β : Γ →* MulAut (Fin r → kˣ)} {z : Γ → Fin r → kˣ}
    (law : ∀ g h, z (g * h) = z g * β g (z h)) : z 1 = 1 := by
  have h := law 1 1
  simp only [mul_one, map_one, MulAut.one_apply] at h
  exact (mul_left_cancel (a := z 1) (by simpa [mul_one] using h)).symm

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace k] [T2Space k]
  [IsAlgClosed k] [CharZero k] in
private lemma z_mul_inv {β : Γ →* MulAut (Fin r → kˣ)} {z : Γ → Fin r → kˣ}
    (law : ∀ g h, z (g * h) = z g * β g (z h)) (u : Γ) :
    z u * β u (z u⁻¹) = 1 := by
  rw [← law u u⁻¹, mul_inv_cancel, z_one law]

private lemma finite_sub_intersection {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] {ι : Type*} (Z : ι → Set α)
    (hZ : ∀ i, IsClosed (Z i)) :
    ∃ F : Finset ι, (⋂ i ∈ F, Z i) = ⋂ i, Z i := by
  classical
  have hcomp : IsCompact (⋃ i, (Z i)ᶜ) := TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun i => (Z i)ᶜ)
    (fun i => (hZ i).isOpen_compl) Set.Subset.rfl
  refine ⟨F, Set.Subset.antisymm ?_
    (fun y hy => Set.mem_iInter₂.mpr fun i _ => Set.mem_iInter.mp hy i)⟩
  intro y hy
  rw [Set.mem_iInter]
  intro i
  by_contra hni
  have hyU : y ∈ ⋃ j, (Z j)ᶜ := Set.mem_iUnion.mpr ⟨i, hni⟩
  rcases Set.mem_iUnion₂.mp (hF hyU) with ⟨j, hjF, hyj⟩
  exact hyj (Set.mem_iInter₂.mp hy j hjF)

omit [TopologicalSpace k] [T2Space k] [IsAlgClosed k] [CharZero k] in
private lemma card_roots_of_unity_le (m : ℕ) (hm : 0 < m) :
    Nat.card {u : kˣ // u ^ m = 1} ≤ m := by
  classical
  let P : Polynomial k := Polynomial.X ^ m - 1
  have hPne : P ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have hlt : (1 : Polynomial k).natDegree < (Polynomial.X ^ m : Polynomial k).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact hm
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_zero] at hdeg
    omega
  have hdegP : P.natDegree ≤ m := by
    have hlt : (1 : Polynomial k).natDegree < (Polynomial.X ^ m : Polynomial k).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact hm
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  let f : {u : kˣ // u ^ m = 1} → P.roots.toFinset := fun u =>
    ⟨u.1.val, by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      have h : (u.1.val : k) ^ m = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val u.2
      rw [h, sub_self]⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val huv
  have : Finite {u : kˣ // u ^ m = 1} := Finite.of_injective f hf
  calc Nat.card {u : kˣ // u ^ m = 1}
      ≤ Nat.card P.roots.toFinset := Nat.card_le_card_of_injective f hf
    _ = P.roots.toFinset.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ m := hdegP

theorem common (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] (op : IsOpen (N : Set Γ))
    (α : Γ →* MulAut E) (β : Γ →* MulAut (Fin r → kˣ))
    (triv : ∀ g ∈ N, α g = 1 ∧ β g = 1)
    (j : (Fin r → kˣ) →* E) (hj : Function.Injective j) (a : E →* A)
    (finiteKer : Set.Finite ((a.comp j).ker : Set (Fin r → kˣ)))
    (regular : ∀ e : E, Continuous (fun t : E => e * t * e⁻¹ * t⁻¹))
    (s : Γ → E) (z : X → Γ → (Fin r → kˣ))
    (cont : ∀ x, Continuous (z x))
    (law : ∀ x g h, z x (g*h) = z x g * β g (z x h))
    (self : ∀ x, ∃ e : E, ∀ g, j (z x g) * s g = e * s g * (α g e)⁻¹)
    (sep : ∀ x y, (∃ b, ∀ g, z x g = b * z y g * (β g b)⁻¹) → x = y) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ) ∧
      (∀ g, g ∈ H ↔ g ∈ N ∧ ∀ x, z x g = 1) ∧
      (∀ x, IsLocallyConstant (z x) ∧ Set.Finite (Set.range (z x)) ∧
        ∃ b : Fin r → kˣ, ∀ g, (b * z x g * (β g b)⁻¹) ^ H.index = 1) ∧
      Finite X ∧ Nat.card X ≤ (H.index ^ r) ^ H.index := by
  classical
  have _ := ‹CharZero k›
  choose e he using self
  have hmemKer : ∀ x g, g ∈ N → z x g ∈ (a.comp j).ker := by
    intro x g hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    have h1 := he x g
    rw [(triv g hg).1, MulAut.one_apply] at h1
    have h2 : j (z x g) = e x * s g * (e x)⁻¹ * (s g)⁻¹ :=
      eq_mul_inv_of_mul_eq h1
    rw [h2, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (a (e x)) (a (s g)), mul_assoc (a (s g)), mul_inv_cancel, mul_one, mul_inv_cancel]
  let K : X → Subgroup Γ := fun x =>
    { carrier := {g | g ∈ N ∧ z x g = 1}
      mul_mem' := by
        rintro g₁ g₂ ⟨hg₁, hz₁⟩ ⟨hg₂, hz₂⟩
        refine ⟨N.mul_mem hg₁ hg₂, ?_⟩
        rw [law x g₁ g₂, hz₁, hz₂, map_one, mul_one]
      one_mem' := ⟨N.one_mem, z_one (law x)⟩
      inv_mem' := by
        rintro g ⟨hg, hz⟩
        refine ⟨N.inv_mem hg, ?_⟩
        have h := law x g g⁻¹
        rw [mul_inv_cancel, z_one (law x), hz, one_mul, (triv g hg).2, MulAut.one_apply] at h
        exact h.symm }
  have hKopen : ∀ x, IsOpen (K x : Set Γ) := by
    intro x
    have hfin : Set.Finite (((a.comp j).ker : Set (Fin r → kˣ)) \ {1}) :=
      finiteKer.sdiff
    have hclosed : IsClosed (((a.comp j).ker : Set (Fin r → kˣ)) \ {1}) :=
      hfin.isClosed
    have hpre : IsOpen ((z x) ⁻¹' ((((a.comp j).ker : Set (Fin r → kˣ)) \ {1})ᶜ)) :=
      hclosed.isOpen_compl.preimage (cont x)
    have heq : (K x : Set Γ) =
        (N : Set Γ) ∩ (z x) ⁻¹' ((((a.comp j).ker : Set (Fin r → kˣ)) \ {1})ᶜ) := by
      ext g
      simp only [K, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not]
      constructor
      · rintro ⟨hg, hz⟩
        exact ⟨hg, fun _ => hz⟩
      · rintro ⟨hg, h⟩
        exact ⟨hg, h (hmemKer x g hg)⟩
    rw [heq]
    exact op.inter hpre
  have hKfin : ∀ x, (K x).FiniteIndex := by
    intro x
    have hrel : (K x).relIndex N ≠ 0 := by
      let φ : N →* (Fin r → kˣ) :=
        { toFun := fun g => z x g.1
          map_one' := z_one (law x)
          map_mul' := fun g₁ g₂ => by
            change z x (g₁.1 * g₂.1) = z x g₁.1 * z x g₂.1
            rw [law x g₁.1 g₂.1, (triv g₁.1 g₁.2).2, MulAut.one_apply] }
      have hker : φ.ker = (K x).subgroupOf N := by
        ext ⟨g, hg⟩
        simp [φ, K, Subgroup.mem_subgroupOf, hg]
      have hfin_range : Set.Finite (Set.range φ) := by
        refine finiteKer.subset ?_
        rintro _ ⟨⟨g, hg⟩, rfl⟩
        exact hmemKer x g hg
      have : Finite (N ⧸ φ.ker) := by
        have e1 := QuotientGroup.quotientKerEquivRange φ
        have : Finite φ.range := hfin_range.to_subtype
        exact Finite.of_equiv φ.range e1.symm
      rw [Subgroup.relIndex, ← hker]
      exact Subgroup.index_ne_zero_of_finite
    have hidx : (K x).index = (K x).relIndex N * N.index := by
      have hle : K x ≤ N := fun g hg => hg.1
      exact (Subgroup.relIndex_mul_index hle).symm
    refine ⟨?_⟩
    rw [hidx]
    exact mul_ne_zero hrel Subgroup.FiniteIndex.index_ne_zero
  let Z : X → Set E := fun x => {t : E | e x * t * (e x)⁻¹ * t⁻¹ = 1}
  have hZclosed : ∀ x, IsClosed (Z x) := fun x =>
    isClosed_singleton.preimage (regular (e x))
  obtain ⟨F, hF⟩ := finite_sub_intersection Z hZclosed
  let H : Subgroup Γ := N ⊓ ⨅ x : X, K x
  have hHmem : ∀ g, g ∈ H ↔ g ∈ N ∧ ∀ x, z x g = 1 := by
    intro g
    simp only [H, Subgroup.mem_inf, Subgroup.mem_iInf, K, Subgroup.mem_mk]
    exact ⟨fun ⟨hg, h⟩ => ⟨hg, fun x => (h x).2⟩, fun ⟨hg, h⟩ => ⟨hg, fun x => ⟨hg, h x⟩⟩⟩
  have hHfinEq : H = N ⊓ ⨅ x ∈ F, K x := by
    ext g
    rw [hHmem]
    simp only [Subgroup.mem_inf, Subgroup.mem_iInf, K, Subgroup.mem_mk]
    constructor
    · rintro ⟨hg, hz⟩
      exact ⟨hg, fun x _ => ⟨hg, hz x⟩⟩
    · rintro ⟨hg, hFmem⟩
      refine ⟨hg, fun x => ?_⟩
      have hsF : s g ∈ ⋂ y ∈ F, Z y := by
        rw [Set.mem_iInter₂]
        intro y hy
        have h1 := he y g
        rw [(triv g hg).1, MulAut.one_apply, (hFmem y hy).2, map_one, one_mul] at h1
        change e y * s g * (e y)⁻¹ * (s g)⁻¹ = 1
        rw [← h1, mul_inv_cancel]
      rw [hF] at hsF
      have hsx : e x * s g * (e x)⁻¹ * (s g)⁻¹ = 1 := Set.mem_iInter.mp hsF x
      have h1 := he x g
      rw [(triv g hg).1, MulAut.one_apply] at h1
      have h2 : j (z x g) = 1 := by
        rw [eq_mul_inv_of_mul_eq h1, hsx]
      exact hj (h2.trans (map_one j).symm)
  have hHnormal : H.Normal := by
    constructor
    intro g hg u
    rw [hHmem] at hg ⊢
    refine ⟨‹N.Normal›.conj_mem g hg.1 u, fun x => ?_⟩
    rw [law x (u * g) u⁻¹, law x u g, hg.2 x, map_one, mul_one,
      map_mul, (triv g hg.1).2, mul_one, z_mul_inv (law x) u]
  have hHopen : IsOpen (H : Set Γ) := by
    rw [hHfinEq]
    have hcarrier : ((N ⊓ ⨅ x ∈ F, K x : Subgroup Γ) : Set Γ) =
        (N : Set Γ) ∩ ⋂ x ∈ F, (K x : Set Γ) := by
      ext g
      simp
    rw [hcarrier]
    exact op.inter (isOpen_biInter_finset fun x _ => hKopen x)
  have hinf_fin : ∀ (S₁ S₂ : Subgroup Γ), S₁.FiniteIndex → S₂.FiniteIndex →
      (S₁ ⊓ S₂).FiniteIndex := by
    intro S₁ S₂ h1 h2
    have : Finite (Γ ⧸ S₁) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (Γ ⧸ S₂) := Subgroup.finite_quotient_of_finiteIndex
    let ι : (Γ ⧸ (S₁ ⊓ S₂)) → (Γ ⧸ S₁) × (Γ ⧸ S₂) :=
      Quotient.lift (fun g => ((g : Γ ⧸ S₁), (g : Γ ⧸ S₂))) (fun g₁ g₂ hrel => by
        have hm : g₁⁻¹ * g₂ ∈ S₁ ⊓ S₂ := QuotientGroup.leftRel_apply.mp hrel
        exact Prod.ext (QuotientGroup.eq.mpr hm.1) (QuotientGroup.eq.mpr hm.2))
    have hι : Function.Injective ι := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h => ?_) hq
      have h1' : g₁⁻¹ * g₂ ∈ S₁ := QuotientGroup.eq.mp (congrArg Prod.fst h)
      have h2' : g₁⁻¹ * g₂ ∈ S₂ := QuotientGroup.eq.mp (congrArg Prod.snd h)
      exact QuotientGroup.eq.mpr ⟨h1', h2'⟩
    have : Finite (Γ ⧸ (S₁ ⊓ S₂)) := Finite.of_injective ι hι
    exact ⟨Subgroup.index_ne_zero_of_finite⟩
  have hHfin : H.FiniteIndex := by
    rw [hHfinEq]
    have hFfin : ∀ G : Finset X, (⨅ x ∈ G, K x).FiniteIndex := fun G => by
      induction G using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, iInf_false, iInf_top]
        infer_instance
      | insert a s ha ih =>
        rw [Finset.iInf_insert]
        exact hinf_fin (K a) (⨅ x ∈ s, K x) (hKfin a) ih
    exact hinf_fin N (⨅ x ∈ F, K x) inferInstance (hFfin F)
  have : H.Normal := hHnormal
  have : H.FiniteIndex := hHfin
  have hHconst : ∀ x g h, h ∈ H → z x (g * h) = z x g := by
    intro x g h hh
    rw [law x g h, ((hHmem h).mp hh).2 x, map_one, mul_one]
  have hHlc : ∀ x, IsLocallyConstant (z x) := by
    intro x
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hopen : IsOpen ((fun t => g * t) '' (H : Set Γ)) :=
      (Homeomorph.mulLeft g).isOpenMap _ hHopen
    have hmem : g ∈ (fun t => g * t) '' (H : Set Γ) := ⟨1, H.one_mem, mul_one g⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    rcases hy with ⟨h, hh, rfl⟩
    exact hHconst x g h hh
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (Γ ⧸ H) := Fintype.ofFinite (Γ ⧸ H)
  let zQ : X → (Γ ⧸ H) → (Fin r → kˣ) := fun x =>
    Quotient.lift (z x) (fun g₁ g₂ hrel => by
      have hh : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      have h2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [h2, hHconst x g₁ _ hh])
  have hHrangeFin : ∀ x, Set.Finite (Set.range (z x)) := by
    intro x
    have hsub : Set.range (z x) ⊆ Set.range (zQ x) := by
      rintro _ ⟨g, rfl⟩
      exact ⟨(g : Γ ⧸ H), rfl⟩
    exact (Set.finite_range (zQ x)).subset hsub
  have hmpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hcardQ : Fintype.card (Γ ⧸ H) = H.index := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  have havg : ∀ x : X, ∃ b : Fin r → kˣ, ∀ g : Γ,
      (b * z x g * (β g b)⁻¹) ^ H.index = 1 := by
    intro x
    let P : Fin r → kˣ := ∏ q : Γ ⧸ H, zQ x q
    have hroots : ∀ i : Fin r, ∃ u : kˣ, u ^ H.index = (P i)⁻¹ := fun i =>
      AbelianCharacterDescent.units_divisible_of_isAlgClosed (P i)⁻¹ hmpos
    choose b hb using hroots
    refine ⟨b, fun g => ?_⟩
    have hbm : b ^ H.index = P⁻¹ := by
      funext i
      exact hb i
    have hprod_shift : P = (z x g) ^ H.index * β g P := by
      have heq : ∏ q : Γ ⧸ H, zQ x (g • q) = P :=
        Equiv.prod_comp (MulAction.toPerm g) (zQ x)
      have hterm : ∀ q : Γ ⧸ H, zQ x (g • q) = z x g * β g (zQ x q) := by
        intro q
        refine Quotient.inductionOn' q fun h => ?_
        exact law x g h
      calc P = ∏ q : Γ ⧸ H, zQ x (g • q) := heq.symm
        _ = ∏ q : Γ ⧸ H, (z x g * β g (zQ x q)) := Finset.prod_congr rfl fun q _ => hterm q
        _ = (z x g) ^ H.index * β g P := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardQ, map_prod]
    calc (b * z x g * (β g b)⁻¹) ^ H.index
        = b ^ H.index * (z x g) ^ H.index * (β g (b ^ H.index))⁻¹ := by
            rw [mul_pow, mul_pow, inv_pow, ← map_pow]
      _ = P⁻¹ * (z x g) ^ H.index * (β g P⁻¹)⁻¹ := by rw [hbm]
      _ = ((z x g) ^ H.index * β g P)⁻¹ * (z x g) ^ H.index * β g P := by
            rw [map_inv, inv_inv, ← hprod_shift]
      _ = 1 := by group
  choose b hb using havg
  let w : X → (Γ ⧸ H) → (Fin r → {u : kˣ // u ^ H.index = 1}) := fun x q i =>
    Quotient.liftOn' q
      (fun g => ⟨(b x * z x g * (β g (b x))⁻¹) i, congrFun (hb x g) i⟩)
      (fun g₁ g₂ hrel => by
        have hh : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        have h2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        apply Subtype.ext
        dsimp only
        rw [h2, hHconst x g₁ _ hh, map_mul, (triv _ ((hHmem _).mp hh).1).2, mul_one])
  have hw_inj : Function.Injective w := by
    intro x y hxy
    apply sep x y
    refine ⟨(b x)⁻¹ * b y, fun g => ?_⟩
    have hq : ∀ i, (b x * z x g * (β g (b x))⁻¹) i = (b y * z y g * (β g (b y))⁻¹) i := by
      intro i
      exact congrArg Subtype.val (congrFun (congrFun hxy (g : Γ ⧸ H)) i)
    have heqg : b x * z x g * (β g (b x))⁻¹ = b y * z y g * (β g (b y))⁻¹ := funext hq
    calc z x g
        = (b x)⁻¹ * (b x * z x g * (β g (b x))⁻¹) * β g (b x) := by group
      _ = (b x)⁻¹ * (b y * z y g * (β g (b y))⁻¹) * β g (b x) := by rw [heqg]
      _ = (b x)⁻¹ * b y * z y g * (β g ((b x)⁻¹ * b y))⁻¹ := by
            rw [map_mul, map_inv, mul_inv_rev, inv_inv]
            group
  have : Finite {u : kˣ // u ^ H.index = 1} := by
    let P : Polynomial k := Polynomial.X ^ H.index - 1
    have hPne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have hlt : (1 : Polynomial k).natDegree < (Polynomial.X ^ H.index : Polynomial k).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        exact hmpos
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow,
        Polynomial.natDegree_zero] at hdeg
      omega
    let f : {u : kˣ // u ^ H.index = 1} → P.roots.toFinset := fun u =>
      ⟨u.1.val, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        have h : (u.1.val : k) ^ H.index = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val u.2
        rw [h, sub_self]⟩
    exact Finite.of_injective f fun u v huv =>
      Subtype.ext (Units.ext (congrArg Subtype.val huv))
  have : Finite X := Finite.of_injective w hw_inj
  have hcardX : Nat.card X ≤ (H.index ^ r) ^ H.index := by
    calc Nat.card X
        ≤ Nat.card ((Γ ⧸ H) → (Fin r → {u : kˣ // u ^ H.index = 1})) :=
          Nat.card_le_card_of_injective w hw_inj
      _ = (Nat.card (Fin r → {u : kˣ // u ^ H.index = 1})) ^ Nat.card (Γ ⧸ H) :=
          Nat.card_fun
      _ = ((Nat.card {u : kˣ // u ^ H.index = 1}) ^ Nat.card (Fin r)) ^ H.index := by
          rw [Nat.card_fun]
          rfl
      _ = ((Nat.card {u : kˣ // u ^ H.index = 1}) ^ r) ^ H.index := by
          rw [Nat.card_fin]
      _ ≤ (H.index ^ r) ^ H.index := by
          gcongr
          exact card_roots_of_unity_le H.index hmpos
  exact ⟨H, hHnormal, hHfin, hHopen, hHmem,
    fun x => ⟨hHlc x, hHrangeFin x, b x, hb x⟩, ‹Finite X›, hcardX⟩

end Liuxiv.CentralSelfTwistFiniteness
