import Mathlib

theorem ct_affine {k R ι : Type} [Field k] [CommRing R] [Algebra k R] [Fintype ι] [DecidableEq ι]
    (τ : k →ₗ[k] R) (hτ : ∀ a b, τ a * τ b = 0) (o : ι → R) (f : MvPolynomial ι R) :
    ∃ c : ι → R, ∀ v : ι → k,
      MvPolynomial.eval (fun a => o a + τ (v a)) f = MvPolynomial.eval o f + ∑ a, c a * τ (v a) := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0, fun v => by simp⟩
  | add f g hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    refine ⟨c + d, fun v => ?_⟩
    simp only [map_add, hc, hd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X f b hf =>
    obtain ⟨c, hc⟩ := hf
    refine ⟨fun a => c a * o b + if a = b then MvPolynomial.eval o f else 0, fun v => ?_⟩
    simp only [map_mul, hc, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 : (∑ a, c a * τ (v a)) * τ (v b) = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun a _ => by rw [mul_assoc, hτ, mul_zero]
    have h2 : (∑ a, c a * o b * τ (v a)) = (∑ a, c a * τ (v a)) * o b := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h2]
    linear_combination h1

theorem ct_coords {k ι : Type} [Field k] [Fintype ι] (T : Submodule k (ι → k)) :
    ∃ (d : ℕ) (idx : Fin d ↪ ι), Function.Bijective (fun (v : T) (i : Fin d) => v.1 (idx i)) := by
  let g : ι → Module.Dual k T := fun a => (LinearMap.proj a).comp T.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k g
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let en := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, ⟨fun i => a (en i), ha.comp en.injective⟩, ?_⟩
  let L : T →ₗ[k] (Fin (Fintype.card κ) → k) := LinearMap.pi fun i => g (a (en i))
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : ∀ j, g (a j) v = 0 := fun j => by
      have := congrFun hv (en.symm j)
      simpa [L] using this
    have h2 : ∀ w ∈ Submodule.span k (Set.range (g ∘ a)), w v = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h1 j
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    apply Subtype.ext
    funext i
    exact h2 (g i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hle : Fintype.card κ ≤ Module.finrank k T := by
    rw [← Subspace.dual_finrank_eq]
    exact hli.fintype_card_le_finrank
  have hle' : Module.finrank k T ≤ Fintype.card κ := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using le_antisymm hle' hle)).1 hinj
  exact ⟨hinj, hsurj⟩

theorem Conjectures.LanglandsBridges.BridgeV1CongruenceTangentCoordinates : (by
  classical
  exact
    ∀ (k R S G H : Type) [Field k] [CommRing R] [Algebra k R] [CommRing S] [Group G] [Group H]
      (n q : ℕ) (τ : k →ₗ[k] R) (red : R →+* S) (fr : R →+* R)
      (p : G →* H) (φ : G →* G) (ρ : G →* Matrix (Fin n) (Fin n) R)
      (P : Set (MvPolynomial (Fin n × Fin n) R)),
    let lift := fun v : (Fin n × Fin n) → k =>
      (1 : Matrix (Fin n) (Fin n) R) + Matrix.of (fun i j => τ (v (i,j)))
    let cut := fun v => ∀ f ∈ P, MvPolynomial.eval
      (fun a : Fin n × Fin n => lift v a.1 a.2) f = 0
    1 < q →
    Function.Injective τ →
    (∀ a b, τ a * τ b = 0) →
    (∀ x, red x = 0 ↔ ∃ a, τ a = x) →
    (∀ a, fr (τ a) = τ (a^q)) →
    Function.Injective ρ →
    (∀ x i j, ρ (φ x) i j = fr (ρ x i j)) →
    (∀ x, p x = 1 ↔ ∀ i j, red (ρ x i j) = red ((1 : Matrix (Fin n) (Fin n) R) i j)) →
    (∀ v, cut v ↔ ∃ x, ρ x = lift v) →
    (∀ v w, lift (v+w) = lift v * lift w) ∧
    ∃ (T : Submodule k ((Fin n × Fin n) → k)) (d : ℕ) (idx : Fin d ↪ Fin n × Fin n)
      (e : p.ker ≃* Multiplicative (Fin d → k)),
      (∀ v, v ∈ T ↔ cut v) ∧
      (∀ v, v ∈ T ↔ ∃ x : p.ker, ρ x.val = lift v) ∧
      (∀ x : p.ker, ∃! v, ρ x.val = lift v) ∧
      (∀ (x : p.ker) v, ρ x.val = lift v → ∀ i, (e x).toAdd i = v (idx i)) ∧
      (∀ x : p.ker, p (φ x.val) = 1) ∧
      ∀ x y : p.ker, φ x.val = y.val → ∀ i, (e y).toAdd i = ((e x).toAdd i)^q) := by
  classical
  intro k R S G H _ _ _ _ _ _ n q τ red fr p φ ρ P lift cut hq hτi hτ hred hfr hρ hφ hp hcut
  have lift_ap : ∀ v i j, lift v i j = (1 : Matrix (Fin n) (Fin n) R) i j + τ (v (i,j)) :=
    fun v i j => rfl
  have cut_iff : ∀ v, cut v ↔ ∀ f ∈ P, MvPolynomial.eval
      (fun a : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) R) a.1 a.2 + τ (v a)) f = 0 :=
    fun v => Iff.rfl
  have lift_inj : Function.Injective lift := by
    intro v w h
    funext ⟨i, j⟩
    have := congrFun (congrFun h i) j
    rw [lift_ap, lift_ap] at this
    exact hτi (add_left_cancel this)
  have lift_add : ∀ v w, lift (v+w) = lift v * lift w := by
    intro v w
    have hz : (Matrix.of (fun i j => τ (v (i,j))) : Matrix (Fin n) (Fin n) R) *
        Matrix.of (fun i j => τ (w (i,j))) = 0 := by
      ext i j
      simp [Matrix.mul_apply, hτ]
    have hs : (Matrix.of (fun i j => τ ((v+w) (i,j))) : Matrix (Fin n) (Fin n) R) =
        Matrix.of (fun i j => τ (v (i,j))) + Matrix.of (fun i j => τ (w (i,j))) := by
      ext i j
      simp
    show (1 : Matrix (Fin n) (Fin n) R) + _ = (1 + _) * (1 + _)
    rw [hs, add_mul, mul_add, mul_add, hz]
    simp only [one_mul, mul_one, add_zero]
    abel
  have lift_zero : lift 0 = 1 := by
    ext i j
    rw [lift_ap]
    simp
  have cut_zero : cut 0 := (hcut 0).2 ⟨1, by rw [map_one, lift_zero]⟩
  have hf0 : ∀ f ∈ P, MvPolynomial.eval
      (fun a : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) R) a.1 a.2) f = 0 := by
    intro f hf
    have := (cut_iff 0).1 cut_zero f hf
    simpa using this
  have cut_add : ∀ v w, cut v → cut w → cut (v+w) := by
    intro v w hv hw
    obtain ⟨x, hx⟩ := (hcut v).1 hv
    obtain ⟨y, hy⟩ := (hcut w).1 hw
    exact (hcut _).2 ⟨x*y, by rw [map_mul, hx, hy, lift_add]⟩
  have cut_smul : ∀ (c : k) v, cut v → cut (c • v) := by
    intro c v hv
    rw [cut_iff] at hv ⊢
    intro f hf
    obtain ⟨d, hd⟩ := ct_affine τ hτ
      (fun a : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) R) a.1 a.2) f
    have h1 := hv f hf
    rw [hd, hf0 f hf, zero_add] at h1 ⊢
    have : ∑ a, d a * τ ((c • v) a) = c • ∑ a, d a * τ (v a) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Pi.smul_apply, map_smul, mul_smul_comm]
    rw [this, h1, smul_zero]
  let T : Submodule k ((Fin n × Fin n) → k) :=
    ⟨⟨⟨{v | cut v}, fun {v w} hv hw => cut_add v w hv hw⟩, cut_zero⟩,
      fun c v hv => cut_smul c v hv⟩
  have hT : ∀ v, v ∈ T ↔ cut v := fun v => Iff.rfl
  have ker_lift : ∀ x v, ρ x = lift v → p x = 1 := by
    intro x v h
    rw [hp]
    intro i j
    rw [h, lift_ap, map_add, (hred _).2 ⟨_, rfl⟩, add_zero]
  have ex_lift : ∀ x, p x = 1 → ∃ v, ρ x = lift v := by
    intro x h
    rw [hp] at h
    have h1 : ∀ a : Fin n × Fin n, ∃ t, τ t = ρ x a.1 a.2 - (1 : Matrix (Fin n) (Fin n) R) a.1 a.2 :=
      fun a => (hred _).1 (by rw [map_sub, h, sub_self])
    choose v hv using h1
    refine ⟨v, ?_⟩
    ext i j
    rw [lift_ap, hv (i,j)]
    ring
  have hV : ∀ x : p.ker, ∃ v, ρ x.val = lift v := fun x => ex_lift _ x.2
  choose V hVl using hV
  have V_eq : ∀ (x : p.ker) v, ρ x.val = lift v → V x = v := fun x v h =>
    lift_inj ((hVl x).symm.trans h)
  have V_mem : ∀ x, V x ∈ T := fun x => (hcut _).2 ⟨x.val, hVl x⟩
  have hφl : ∀ x v, ρ x = lift v → ρ (φ x) = lift (fun a => (v a)^q) := by
    intro x v h
    ext i j
    have h1 : fr ((1 : Matrix (Fin n) (Fin n) R) i j) = (1 : Matrix (Fin n) (Fin n) R) i j := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    rw [hφ, h, lift_ap v i j, map_add, hfr, h1]
    exact (lift_ap (fun a => (v a)^q) i j).symm
  obtain ⟨d, idx, hbij⟩ := ct_coords T
  let e0 : p.ker →* Multiplicative (Fin d → k) :=
    { toFun := fun x => Multiplicative.ofAdd (fun i => V x (idx i))
      map_one' := by
        rw [V_eq 1 0 (by rw [lift_zero]; exact map_one ρ)]
        rfl
      map_mul' := fun x y => by
        rw [V_eq (x*y) (V x + V y) (by
          rw [lift_add, ← hVl, ← hVl]; exact map_mul ρ _ _)]
        rfl }
  have e0b : Function.Bijective e0 := by
    constructor
    · intro x y h
      have h1 : (⟨V x, V_mem x⟩ : T) = ⟨V y, V_mem y⟩ := hbij.1 (Multiplicative.ofAdd.injective h)
      have h2 : V x = V y := congrArg Subtype.val h1
      exact Subtype.ext (hρ (by rw [hVl, hVl, h2]))
    · intro z
      obtain ⟨v, hv⟩ := hbij.2 z.toAdd
      obtain ⟨x, hx⟩ := (hcut v.1).1 v.2
      refine ⟨⟨x, ker_lift x _ hx⟩, ?_⟩
      show Multiplicative.ofAdd (fun i => V ⟨x, ker_lift x _ hx⟩ (idx i)) = z
      rw [V_eq ⟨x, ker_lift x _ hx⟩ v.1 hx]
      exact congrArg Multiplicative.ofAdd hv
  have he : ∀ x i, ((MulEquiv.ofBijective e0 e0b) x).toAdd i = V x (idx i) := fun x i => rfl
  refine ⟨lift_add, T, d, idx, MulEquiv.ofBijective e0 e0b, hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hT, hcut]
    exact ⟨fun ⟨x, hx⟩ => ⟨⟨x, ker_lift x _ hx⟩, hx⟩, fun ⟨x, hx⟩ => ⟨x.val, hx⟩⟩
  · exact fun x => ⟨V x, hVl x, fun v hv => (V_eq x v hv).symm⟩
  · intro x v hv i
    rw [he, V_eq x v hv]
  · exact fun x => ker_lift _ (fun a => (V x a)^q) (hφl _ _ (hVl x))
  · intro x y hxy i
    rw [he, he, V_eq y (fun a => (V x a)^q) (hxy ▸ hφl _ _ (hVl x))]
