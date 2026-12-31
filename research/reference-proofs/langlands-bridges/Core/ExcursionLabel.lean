import Mathlib

section
namespace ExcLabel

variable {k : Type} [Field k]

def alg (G : Type) (l : ℕ) (u : G → Matrix (Fin l) (Fin l) k) (S : Set G) :=
  Submodule.span k (u '' S)

def red (l : ℕ) (L : Submodule k (Matrix (Fin l) (Fin l) k)) :=
  1 ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, x*y ∈ L) ∧
  ∀ x ∈ L, ((∀ y ∈ L, (x*y).trace = 0) → x = 0)

def coeff (l : ℕ) (L : Subfield k) (x : Matrix (Fin l) (Fin l) k) :=
  ∀ i j, x i j ∈ L

def Table {Γ J P : Type} [Group Γ] [Group J] [Group P]
    {n : ℕ} (r : J →* Matrix (Fin n) (Fin n) k)
    (p : J →* P) (δ : Γ →* P) (τ : Γ → k)
    (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k)
    (S : Finset Γ) (x : Γ → J) :=
  red n (alg J n r (x '' (S : Set Γ))) ∧
  (∀ γ ∈ S, p (x γ) = δ γ) ∧
  (∀ γ ∈ S, ∀ η ∈ S, (r (x γ) * r (x η)).trace = τ (γ * η)) ∧
  (∀ γ ∈ S, ∀ η ∈ S, (γ * η ∈ S → x (γ * η) = x γ * x η)) ∧
  ∀ l (y : Fin l → Γ), ((∀ j, y j ∈ S) → ∀ u ∈ inv l,
    u (fun j => x (y j)) = ev l y u)

end ExcLabel
end

section
namespace ExcLabel

private theorem compact_zero {G : Type} [Group G] [TopologicalSpace G]
    (d : G → ℤ) (hd : ∀ g h, d (g*h) = d g + d h) (hc : Continuous d)
    (H : Subgroup G) (hH : IsCompact (H : Set G)) (g : G) (hg : g ∈ H) : d g = 0 := by
  have hpow (m : ℕ) : d (g^m) = (m : ℤ) * d g := by
    induction m with
    | zero =>
      have h := hd 1 1
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      omega
    | succ m ih => rw [pow_succ, hd, ih, Nat.cast_succ, add_mul, one_mul]
  by_contra hn
  have hi : Function.Injective (fun m : ℕ => d (g^m)) := by
    intro x y h
    simp only [hpow] at h
    exact_mod_cast mul_right_cancel₀ hn h
  apply Set.infinite_range_of_injective hi
  apply (hH.image hc).finite_of_discrete.subset
  rintro _ ⟨m, rfl⟩
  exact ⟨g^m, H.pow_mem hg m, rfl⟩

set_option maxHeartbeats 1000000 in
theorem twist : (by
  classical
  exact
    ∀ (k G X I J₀ V₀ R : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
      [CommRing R] [Algebra k R] (Q₀ K : Subgroup G) (act : X → G → X)
      (d₀ : G → I → ℤ) (D : X → I → ℤ) (z : I → G) (N : ℕ) (ω : I → kˣ),
      let eval := fun (α : I → kˣ) (u : I → ℤ) => ∏ i, (α i) ^ (u i)
      let tw := fun (α : I → kˣ) (f : X → k) (x : X) =>
        ((eval α (D x))⁻¹).val * f x
      0 < N →
      (∀ x, act x 1 = x) →
      (∀ x g h, act (act x g) h = act x (g*h)) →
      (∀ g h i, d₀ (g*h) i = d₀ g i + d₀ h i) →
      (∀ i, Continuous (fun g => d₀ g i)) →
      (∀ g ∈ Q₀, ∀ i, d₀ g i = 0) →
      (∀ x g i, D (act x g) i = D x i + d₀ g i) →
      (∀ i g, z i * g = g * z i) →
      (∀ i j, d₀ (z i) j = if i = j then (N : ℤ) else 0) →
      IsOpen (K : Set G) → IsCompact (K : Set G) →
      ∀ (C P₀ L : Submodule k (X → k)) [FiniteDimensional k ↥L]
        (cosets : J₀ → Finset G) (δ₀ : J₀ → I → ℤ)
        (A : J₀ → Module.End k ↥P₀) (T : J₀ → Module.End k ↥L)
        (S : R →ₐ[k] Module.End k ↥L)
        (test₀ : V₀ → J₀) (sat₀ : V₀ → k),
        P₀ ≠ ⊥ → P₀ ≤ C →
        (∀ f ∈ P₀, ∀ g ∈ K, ∀ x, f (act x g) = f x) →
        (∀ f ∈ P₀, ∀ i x, f (act x (z i)) = (ω i).val * f x) →
        (∀ α, ∀ f ∈ C, tw α f ∈ C) →
        (∀ f, (f ∈ L ↔ f ∈ C ∧ (∀ g ∈ K, ∀ x, f (act x g) = f x) ∧
          ∀ i x, f (act x (z i)) = f x)) →
        (∀ j, ∀ g ∈ cosets j, d₀ g = δ₀ j) →
        (∀ j (f : ↥P₀) x, (A j f).val x = ∑ g ∈ cosets j, f.val (act x g)) →
        (∀ j (f : ↥L) x, (T j f).val x = ∑ g ∈ cosets j, f.val (act x g)) →
        (∀ r j, Commute (S r) (T j)) →
        (∀ v (f : ↥P₀), A (test₀ v) f = sat₀ v • f) →
        let intertwines := fun α (u : ↥P₀ →ₗ[k] ↥L) =>
          ∀ j f, T j (u f) = ((eval α (δ₀ j))⁻¹).val • u (A j f)
        ∃ (α : I → kˣ) (θ : G →* kˣ) (u : ↥P₀ →ₗ[k] ↥L),
          (∀ g, θ g = eval α (d₀ g)) ∧ IsOpen (θ.ker : Set G) ∧
          (∀ g ∈ Q₀, θ g = 1) ∧
          (∀ H : Subgroup G, (IsCompact (H : Set G) → ∀ g ∈ H, θ g = 1)) ∧
          (∀ i, θ (z i) = ω i) ∧
          Function.Injective u ∧ (∀ f, (u f).val = tw α f.val) ∧
          intertwines α u) := by
  classical
  intro k G X I J₀ V₀ R _ _ _ _ _ _ _ _ _ Q₀ K act d₀ D z N ω eval tw
    hN _ _ hd hdc hq hD _ hz _ hk C P₀ L _ cosets δ₀ A T S test₀ sat₀
    _ hp hinv hcen ht hL hcos hA hT _ _ intertwines
  have aux (i : I) : ∃ t : kˣ, t ^ N = ω i := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (ω i : k) hN
    have hne : x ≠ 0 := by
      intro h
      rw [h, zero_pow hN.ne'] at hx
      exact (ω i).ne_zero hx.symm
    refine ⟨Units.mk0 x hne, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact hx
  choose α hα using aux
  have hadd (a b : I → ℤ) :
      eval α (a+b) = eval α a * eval α b := by
    simp only [eval, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  have h1 (i : I) : d₀ 1 i = 0 := by
    have hx := hd 1 1 i
    rw [one_mul] at hx
    omega
  have hone (g : G) (hg : ∀ i, d₀ g i = 0) : eval α (d₀ g) = 1 := by
    simp [eval, hg]
  let θ : G →* kˣ :=
    { toFun := fun g => eval α (d₀ g)
      map_one' := hone 1 h1
      map_mul' := fun g h => by
        rw [show d₀ (g*h) = d₀ g + d₀ h from funext (hd g h), hadd] }
  have hc (H : Subgroup G) (hH : IsCompact (H : Set G)) (g : G) (hg : g ∈ H) :
      θ g = 1 :=
    hone g fun i => compact_zero (fun x => d₀ x i) (fun x y => hd x y i) (hdc i) H hH g hg
  have hθ (i : I) : θ (z i) = ω i := by
    change ∏ j, α j ^ d₀ (z i) j = ω i
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [hz, hα]
    · intro j _ hji
      simp [hz, Ne.symm hji]
  have he (x : X) (g : G) : eval α (D (act x g)) = eval α (D x) * θ g := by
    rw [show D (act x g) = D x + d₀ g from funext (hD x g)]
    exact hadd _ _
  have hmem (f : ↥P₀) : tw α f.val ∈ L := by
    refine (hL _).mpr ⟨ht α _ (hp f.property), ?_, ?_⟩
    · intro g hg x
      simp only [tw, he, hc K hk g hg, mul_one, hinv _ f.property g hg x]
    · intro i x
      simp only [tw, he, hθ, hcen _ f.property, mul_inv_rev, Units.val_mul]
      calc
        _ = (((ω i)⁻¹).val * (ω i).val) * (((eval α (D x))⁻¹).val * f.val x) := by ring
        _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let u : ↥P₀ →ₗ[k] ↥L :=
    { toFun := fun f => ⟨tw α f.val, hmem f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        exact mul_add _ _ _
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext x
        exact mul_left_comm _ _ _ }
  refine ⟨α, θ, u, fun _ => rfl, ?_, fun g hg => hone g (hq g hg), hc, hθ, ?_,
    fun _ => rfl, ?_⟩
  · exact (isOpen_discrete {a : I → ℤ | eval α a = 1}).preimage
      (show Continuous d₀ from continuous_pi hdc)
  · intro f g h
    apply Subtype.ext
    funext x
    exact mul_left_cancel₀ ((eval α (D x))⁻¹).ne_zero
      (congrFun (congrArg Subtype.val h) x)
  · intro j f
    apply Subtype.ext
    funext x
    change (T j (u f)).val x = ((eval α (δ₀ j))⁻¹).val * (tw α (A j f).val x)
    rw [hT]
    simp only [tw, hA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    change tw α f.val (act x g) = _
    have hθg : θ g = eval α (δ₀ j) := congrArg (eval α) (hcos j g hg)
    simp only [tw, he, hθg, mul_inv_rev, Units.val_mul, mul_assoc]

end ExcLabel
end

section
namespace ExcLabel

/-- On a minimal nonzero invariant subspace the commutative algebra acts by scalars. -/
theorem common {k R V : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (S : R →ₐ[k] Module.End k V) (W : Submodule k V) (hn : W ≠ ⊥)
    (hs : ∀ r x, x ∈ W → S r x ∈ W) :
    ∃ (χ : R →ₐ[k] k) (e : V), e ≠ 0 ∧ e ∈ W ∧ ∀ r, S r e = χ r • e := by
  let C : Set (Submodule k V) := {U | U ≠ ⊥ ∧ U ≤ W ∧ ∀ r x, x ∈ U → S r x ∈ U}
  obtain ⟨U, ⟨hu, huw, hsu⟩, hmin⟩ :=
    wellFounded_lt.has_min C (show C.Nonempty from ⟨W,hn,le_rfl,hs⟩)
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hu
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  have scale (r : R) : ∃ c : k, S r e = c • e := by
    let T : Module.End k U := (S r).restrict (hsu r)
    obtain ⟨c,hc⟩ := T.exists_eigenvalue
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    let Z := U ⊓ (S r).eigenspace c
    have hz : Z ≠ ⊥ := by
      have hv' : v.val ∈ Z :=
        ⟨v.property, Module.End.mem_eigenspace_iff.mpr
          (congrArg Subtype.val hv.apply_eq_smul)⟩
      intro h
      rw [h, Submodule.mem_bot] at hv'
      exact hv.2 (Subtype.ext hv')
    have hzc : Z ∈ C := by
      refine ⟨hz, inf_le_left.trans huw, ?_⟩
      intro t x hx
      refine ⟨hsu t x hx.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      have ht : S r * S t = S t * S r := by rw [← map_mul, mul_comm, map_mul]
      rw [← mul_apply_eq_comp, ht, mul_apply_eq_comp,
        Module.End.mem_eigenspace_iff.mp hx.2, map_smul]
    have heq : Z = U := eq_of_le_of_not_lt inf_le_left (hmin Z hzc)
    have hez : e ∈ Z := heq.symm ▸ he
    exact ⟨c, Module.End.mem_eigenspace_iff.mp hez.2⟩
  choose d hd using scale
  have hinj {a b : k} (h : a • e = b • e) : a = b := smul_left_injective k he0 h
  let χ : R →ₐ[k] k :=
    { toFun := d
      map_zero' := hinj (by rw [← hd, map_zero, zero_smul]; rfl)
      map_one' := hinj (by rw [← hd, map_one, one_smul]; rfl)
      map_add' := fun r t => hinj (by
        rw [← hd, map_add, add_smul, ← hd, ← hd]
        rfl)
      map_mul' := fun r t => hinj (by
        rw [← hd, map_mul, mul_apply_eq_comp, hd t, map_smul, hd r,
          smul_smul, mul_comm])
      commutes' := fun a => hinj (by
        rw [← hd, S.commutes, Module.algebraMap_end_apply]
        rfl) }
  exact ⟨χ, e, he0, huw he, hd⟩

theorem eigen : (by
  classical
  exact
    ∀ (k G X I J₀ V₀ R : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
      [CommRing R] [Algebra k R] (Q₀ K : Subgroup G) (act : X → G → X)
      (d₀ : G → I → ℤ) (D : X → I → ℤ) (z : I → G) (N : ℕ) (ω : I → kˣ),
      let eval := fun (α : I → kˣ) (u : I → ℤ) => ∏ i, (α i) ^ (u i)
      let tw := fun (α : I → kˣ) (f : X → k) (x : X) =>
        ((eval α (D x))⁻¹).val * f x
      0 < N →
      (∀ x, act x 1 = x) →
      (∀ x g h, act (act x g) h = act x (g*h)) →
      (∀ g h i, d₀ (g*h) i = d₀ g i + d₀ h i) →
      (∀ i, Continuous (fun g => d₀ g i)) →
      (∀ g ∈ Q₀, ∀ i, d₀ g i = 0) →
      (∀ x g i, D (act x g) i = D x i + d₀ g i) →
      (∀ i g, z i * g = g * z i) →
      (∀ i j, d₀ (z i) j = if i = j then (N : ℤ) else 0) →
      IsOpen (K : Set G) → IsCompact (K : Set G) →
      ∀ (C P₀ L : Submodule k (X → k)) [FiniteDimensional k ↥L]
        (cosets : J₀ → Finset G) (δ₀ : J₀ → I → ℤ)
        (A : J₀ → Module.End k ↥P₀) (T : J₀ → Module.End k ↥L)
        (S : R →ₐ[k] Module.End k ↥L)
        (test₀ : V₀ → J₀) (sat₀ : V₀ → k),
        P₀ ≠ ⊥ → P₀ ≤ C →
        (∀ f ∈ P₀, ∀ g ∈ K, ∀ x, f (act x g) = f x) →
        (∀ f ∈ P₀, ∀ i x, f (act x (z i)) = (ω i).val * f x) →
        (∀ α, ∀ f ∈ C, tw α f ∈ C) →
        (∀ f, (f ∈ L ↔ f ∈ C ∧ (∀ g ∈ K, ∀ x, f (act x g) = f x) ∧
          ∀ i x, f (act x (z i)) = f x)) →
        (∀ j, ∀ g ∈ cosets j, d₀ g = δ₀ j) →
        (∀ j (f : ↥P₀) x, (A j f).val x = ∑ g ∈ cosets j, f.val (act x g)) →
        (∀ j (f : ↥L) x, (T j f).val x = ∑ g ∈ cosets j, f.val (act x g)) →
        (∀ r j, Commute (S r) (T j)) →
        (∀ v (f : ↥P₀), A (test₀ v) f = sat₀ v • f) →
        let intertwines := fun α (u : ↥P₀ →ₗ[k] ↥L) =>
          ∀ j f, T j (u f) = ((eval α (δ₀ j))⁻¹).val • u (A j f)
        let iso := fun α => Submodule.span k {x : ↥L |
          ∃ (u : ↥P₀ →ₗ[k] ↥L) (f : ↥P₀), intertwines α u ∧ x = u f}
        ∀ (α : I → kˣ) (u : ↥P₀ →ₗ[k] ↥L), Function.Injective u → intertwines α u →
          ∃ (χ : R →ₐ[k] k) (e : ↥L), e ≠ 0 ∧ e ∈ iso α ∧
            (∀ r, S r e = χ r • e) ∧
            (∀ v, T (test₀ v) e = (((eval α (δ₀ (test₀ v)))⁻¹).val * sat₀ v) • e)) := by
  intro k G X I J₀ V₀ R _ _ _ _ _ _ _ _ _ Q₀ K act d₀ D z N ω eval tw
    _ _ _ _ _ _ _ _ _ _ _ C P₀ L _ cosets δ₀ A T S test₀ sat₀
    hp _ _ _ _ _ _ _ _ hcomm hsat intertwines iso α u hu hi
  have hn : iso α ≠ ⊥ := by
    obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    let v : P₀ := ⟨f,hf⟩
    have hv : u v ∈ iso α := Submodule.subset_span ⟨u,v,hi,rfl⟩
    intro h
    rw [h, Submodule.mem_bot] at hv
    exact hf0 (congrArg Subtype.val (hu (hv.trans (map_zero u).symm)))
  have hs (r : R) (x : L) (hx : x ∈ iso α) : S r x ∈ iso α := by
    change x ∈ Submodule.span k _ at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,f,hw,rfl⟩ := hx
      refine Submodule.subset_span ⟨(S r).comp w, f, ?_, rfl⟩
      intro j y
      have hc := DFunLike.congr_fun (hcomm r j).eq (w y)
      change S r (T j (w y)) = T j (S r (w y)) at hc
      rw [LinearMap.comp_apply, ← hc, hw, map_smul]
      rfl
    | zero => rw [map_zero]; exact (iso α).zero_mem
    | add _ _ _ _ ih jh => rw [map_add]; exact (iso α).add_mem ih jh
    | smul _ _ _ ih => rw [map_smul]; exact (iso α).smul_mem _ ih
  obtain ⟨χ,e,he,heα,hχ⟩ := common S (iso α) hn hs
  refine ⟨χ,e,he,heα,hχ,?_⟩
  intro v
  apply Module.End.mem_eigenspace_iff.mp
  refine (show iso α ≤ (T (test₀ v)).eigenspace
    (((eval α (δ₀ (test₀ v)))⁻¹).val * sat₀ v) from ?_) heα
  apply Submodule.span_le.mpr
  rintro _ ⟨w,f,hw,rfl⟩
  apply Module.End.mem_eigenspace_iff.mpr
  rw [hw, hsat, map_smul, mul_smul]

end ExcLabel
end

section
namespace ExcLabel

open Module
variable {k Γ J : Type} [Field k] [Group J]
  {n : ℕ} (r : J →* Matrix (Fin n) (Fin n) k)

def rows (S : Finset Γ) (x : Γ → J) :
    Matrix (Fin n) (Fin n) k →ₗ[k] (↥S → k) where
  toFun a s := (a * r (x s)).trace
  map_add' a b := by ext s; simp only [add_mul, Matrix.trace_add, Pi.add_apply]
  map_smul' c a := by
    ext s
    simp only [smul_mul_assoc, Matrix.trace_smul, RingHom.id_apply, Pi.smul_apply]

theorem row_unique (S : Finset Γ) (x : Γ → J)
    (hr : red n (alg J n r (x '' (S : Set Γ))))
    {a b : Matrix (Fin n) (Fin n) k}
    (ha : a ∈ alg J n r (x '' (S : Set Γ)))
    (hb : b ∈ alg J n r (x '' (S : Set Γ)))
    (h : rows r S x a = rows r S x b) : a = b := by
  apply sub_eq_zero.mp
  apply hr.2.2 _ (Submodule.sub_mem _ ha hb)
  intro u hu
  induction hu using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨_,⟨s,hs,rfl⟩,rfl⟩
    rw [sub_mul, Matrix.trace_sub,sub_eq_zero]
    exact congrFun h ⟨s,hs⟩
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, Matrix.trace_add,hy,hz,add_zero]
  | smul c y _ hy => rw [mul_smul_comm,Matrix.trace_smul,hy,smul_zero]

theorem row_rank (S : Finset Γ) (x y : Γ → J)
    (hr : red n (alg J n r (x '' (S : Set Γ))))
    (ht : ∀ g ∈ S, ∀ h ∈ S, (r (x g)*r (x h)).trace = (r (y g)*r (y h)).trace) :
    finrank k (alg J n r (x '' (S : Set Γ))) ≤
    finrank k (alg J n r (y '' (S : Set Γ))) := by
  let U := alg J n r (x '' (S : Set Γ))
  let V := alg J n r (y '' (S : Set Γ))
  have he : U.map (rows r S x) = V.map (rows r S y) := by
    unfold U V alg
    rw [Submodule.map_span,Submodule.map_span]
    simp only [Set.image_image]
    congr 1
    exact Set.image_congr (fun g hg => funext (fun t => ht g hg t t.property))
  refine le_trans ?_ (Submodule.finrank_map_le (rows r S y) V)
  rw [← he]
  let f : U →ₗ[k] U.map (rows r S x) :=
    ((rows r S x).comp U.subtype).codRestrict _ (fun z => ⟨z,z.property,rfl⟩)
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  intro a b h
  exact Subtype.ext (row_unique r S x hr a.property b.property (congrArg Subtype.val h))

end ExcLabel
end

section
namespace ExcLabel

variable {k Γ J P : Type} [Field k] [Group Γ] [Group J] [Group P] {n : ℕ}

theorem align (r : J →* Matrix (Fin n) (Fin n) k)
    (p : J →* P) (δ : Γ →* P) (τ : Γ → k)
    (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k)
    (hi : ∀ l, ∀ u ∈ inv l, ∀ x : Fin l → J, ∀ g ∈ p.ker,
      u (fun j => g * x j * g⁻¹) = u x)
    (hsep : ∀ l (x y : Fin l → J),
      red n (alg J n r (Set.range x)) → red n (alg J n r (Set.range y)) →
      (∀ u ∈ inv l, u x = u y) → ∃ g ∈ p.ker, ∀ j, g * x j * g⁻¹ = y j)
    (S T : Finset Γ) (x y : Γ → J) (hle : S ⊆ T)
    (hx : Table r p δ τ inv ev S x) (hy : Table r p δ τ inv ev T y)
    (hred : red n (alg J n r (y '' (S : Set Γ))))
    (hspan : alg J n r (y '' (S : Set Γ)) = alg J n r (y '' (T : Set Γ))) :
    ∃ z : Γ → J, Table r p δ τ inv ev T z ∧ (∀ γ ∈ S, z γ = x γ) ∧
      (∀ γ ∈ T, r (z γ) ∈ alg J n r (x '' (S : Set Γ))) := by
  classical
  let e := (Fintype.equivFin S).symm
  let a := fun i => (e i).val
  have ha : ∀ i, a i ∈ S := fun i => (e i).property
  have hrange (w : Γ → J) : Set.range (fun i => w (a i)) = w '' (S : Set Γ) := by
    ext u
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ha i, rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨i, hi'⟩ := e.surjective ⟨γ, hγ⟩
      exact ⟨i, congrArg w (congrArg Subtype.val hi')⟩
  obtain ⟨g, hg, hconj⟩ := hsep _ (fun i => y (a i)) (fun i => x (a i))
    (by rw [hrange]; exact hred) (by rw [hrange]; exact hx.1)
    (fun u hu => (hy.2.2.2.2 _ a (fun i => hle (ha i)) u hu).trans
      (hx.2.2.2.2 _ a ha u hu).symm)
  let z := fun γ => g * y γ * g⁻¹
  have hz : ∀ γ ∈ S, z γ = x γ := by
    intro γ hγ
    obtain ⟨i, hi'⟩ := e.surjective ⟨γ, hγ⟩
    have h : a i = γ := congrArg Subtype.val hi'
    exact h ▸ (show z (a i) = x (a i) from hconj i)
  let C : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k :=
    { toFun := fun M => r g * M * r g⁻¹
      map_add' := by intros; simp only [mul_add, add_mul]
      map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hC (U : Finset Γ) : (alg J n r (y '' (U : Set Γ))).map C =
      alg J n r (z '' (U : Set Γ)) := by
    unfold alg
    rw [Submodule.map_span, Set.image_image, Set.image_image, Set.image_image]
    simp only [C, z, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  have heq : alg J n r (z '' (T : Set Γ)) = alg J n r (x '' (S : Set Γ)) := by
    rw [← hC, ← hspan, hC, Set.image_congr (show Set.EqOn z x (S : Set Γ) from hz)]
  refine ⟨z, ?_, hz, ?_⟩
  · refine ⟨heq.symm ▸ hx.1, ?_, ?_, ?_, ?_⟩
    · intro γ hγ
      have hpg : p g = 1 := hg
      simp [z, hpg, hy.2.1 γ hγ]
    · intro γ hγ η hη
      have hmul : z γ * z η = g * (y γ * y η) * g⁻¹ := by simp [z, mul_assoc]
      rw [← map_mul, hmul, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul,
        inv_mul_cancel, map_one, one_mul, map_mul]
      exact hy.2.2.1 γ hγ η hη
    · intro γ hγ η hη hγη
      simp [z, hy.2.2.2.1 γ hγ η hη hγη, mul_assoc]
    · intro l v hv u hu
      exact (hi l u hu (fun j => y (v j)) g hg).trans (hy.2.2.2.2 l v hv u hu)
  · intro γ hγ
    rw [← heq]
    exact Submodule.subset_span ⟨z γ, ⟨γ, hγ, rfl⟩, rfl⟩

end ExcLabel
end

section
namespace ExcLabel

open Module
variable {k Γ J P : Type} [Field k] [Group Γ] [Group J] [Group P] {n : ℕ}

theorem glue (r : J →* Matrix (Fin n) (Fin n) k)
    (p : J →* P) (δ : Γ →* P) (τ : Γ → k)
    (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k)
    (hr : Function.Injective r)
    (hi : ∀ l, ∀ u ∈ inv l, ∀ x : Fin l → J, ∀ g ∈ p.ker,
      u (fun j => g * x j * g⁻¹) = u x)
    (hsep : ∀ l (x y : Fin l → J),
      red n (alg J n r (Set.range x)) → red n (alg J n r (Set.range y)) →
      (∀ u ∈ inv l, u x = u y) → ∃ g ∈ p.ker, ∀ j, g * x j * g⁻¹ = y j)
    (htab : ∀ U : Finset Γ, ∃ (S : Finset Γ) (x : Γ → J), U ⊆ S ∧
      Table r p δ τ inv ev S x) :
    ∃ σ : Γ →* J, (∀ γ, p (σ γ) = δ γ) ∧
      red n (alg J n r (Set.range σ)) ∧
      (∀ γ η, (r (σ γ) * r (σ η)).trace = τ (γ*η)) ∧
      ∀ l (y : Fin l → Γ), ∀ u ∈ inv l, u (fun j => σ (y j)) = ev l y u := by
  classical
  let sizes : Set ℕ := {d | ∃ (S : Finset Γ) (x : Γ → J),
    Table r p δ τ inv ev S x ∧ finrank k (alg J n r (x '' (S : Set Γ))) = d}
  have hbd : BddAbove sizes := by
    refine ⟨finrank k (Matrix (Fin n) (Fin n) k), ?_⟩
    rintro _ ⟨S,x,_,rfl⟩
    exact Submodule.finrank_le _
  have hne : sizes.Nonempty := by
    obtain ⟨S,x,_,hx⟩ := htab ∅
    exact ⟨_,S,x,hx,rfl⟩
  obtain ⟨_,⟨S,x,hx,rfl⟩,hmax⟩ := hbd.exists_isGreatest_of_nonempty hne
  let U := alg J n r (x '' (S : Set Γ))
  have extend (W : Finset Γ) : ∃ (T : Finset Γ) (z : Γ → J), S ⊆ T ∧ W ⊆ T ∧
      Table r p δ τ inv ev T z ∧ (∀ γ ∈ S, z γ = x γ) ∧
      ∀ γ ∈ T, r (z γ) ∈ U := by
    obtain ⟨T,y,hu,hy⟩ := htab (S ∪ W)
    have hst : S ⊆ T := Finset.subset_union_left.trans hu
    have hspan : alg J n r (y '' (S : Set Γ)) = alg J n r (y '' (T : Set Γ)) := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact Submodule.span_mono (Set.image_mono (Set.image_mono (Finset.coe_subset.mpr hst)))
      exact le_trans (hmax (show finrank k (alg J n r (y '' (T : Set Γ))) ∈ sizes from
        ⟨T,y,hy,rfl⟩)) (row_rank r S x y hx.1 (fun g hg h hh =>
          (hx.2.2.1 g hg h hh).trans (hy.2.2.1 g (hst hg) h (hst hh)).symm))
    obtain ⟨z,hz,hbase,hmem⟩ :=
      align r p δ τ inv ev hi hsep S T x y hst hx hy (hspan.symm ▸ hy.1) hspan
    exact ⟨T,z,hst,Finset.subset_union_right.trans hu,hz,hbase,hmem⟩
  let good (g : Γ) (u : J) := r u ∈ U ∧ ∀ s ∈ S, (r u * r (x s)).trace = τ (g*s)
  have exists_good (g : Γ) : ∃ u, good g u := by
    obtain ⟨T,z,hst,hw,hz,hbase,hmem⟩ := extend {g}
    have hg : g ∈ T := hw (Finset.mem_singleton_self _)
    exact ⟨z g,hmem g hg,fun s hs => by rw [← hbase s hs]; exact hz.2.2.1 g hg s (hst hs)⟩
  choose f hf using exists_good
  have eqf (g : Γ) (u : J) (h : good g u) : f g = u := by
    apply hr
    apply row_unique r S x hx.1 (hf g).1 h.1
    exact funext (fun s => ((hf g).2 s s.property).trans (h.2 s s.property).symm)
  have agree (W : Finset Γ) : ∃ (T : Finset Γ) (z : Γ → J), W ⊆ T ∧
      Table r p δ τ inv ev T z ∧ ∀ g ∈ T, f g = z g := by
    obtain ⟨T,z,hst,hw,hz,hbase,hmem⟩ := extend W
    refine ⟨T,z,hw,hz,fun g hg => eqf _ _ ⟨hmem g hg,?_⟩⟩
    intro s hs
    rw [← hbase s hs]
    exact hz.2.2.1 g hg s (hst hs)
  have hmul (g h : Γ) : f (g*h) = f g * f h := by
    obtain ⟨T,z,hw,hz,hf'⟩ := agree {g,h,g*h}
    have hg : g ∈ T := hw (by simp)
    have hh : h ∈ T := hw (by simp)
    have hgh : g*h ∈ T := hw (by simp)
    rw [hf' _ hgh,hf' _ hg,hf' _ hh]
    exact hz.2.2.2.1 g hg h hh hgh
  let σ : Γ →* J := MonoidHom.mk' f hmul
  refine ⟨σ,?_,?_,?_,?_⟩
  · intro g
    obtain ⟨T,z,hw,hz,hf'⟩ := agree {g}
    have hg : g ∈ T := hw (by simp)
    change p (f g) = _
    rw [hf' _ hg]
    exact hz.2.1 g hg
  · have hsub : x '' (S : Set Γ) ⊆ Set.range σ := by
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨s,eqf s _ ⟨Submodule.subset_span ⟨_,⟨s,hs,rfl⟩,rfl⟩,hx.2.2.1 s hs⟩⟩
    have heq : alg J n r (Set.range σ) = U := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono hsub))
      rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
      exact (hf g).1
    rw [heq]
    exact hx.1
  · intro g h
    obtain ⟨T,z,hw,hz,hf'⟩ := agree {g,h}
    have hg : g ∈ T := hw (by simp)
    have hh : h ∈ T := hw (by simp)
    change (r (f g)*r (f h)).trace = _
    rw [hf' _ hg,hf' _ hh]
    exact hz.2.2.1 g hg h hh
  · intro l y u hu
    obtain ⟨T,z,hw,hz,hf'⟩ := agree (Finset.univ.image y)
    have hy (j) : y j ∈ T := hw (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact (congrArg u (funext (fun j => hf' _ (hy j)))).trans (hz.2.2.2.2 l y hy u hu)

end ExcLabel
end

section
namespace ExcLabel

variable {k : Type} [Field k]

private theorem read_trace {n : ℕ} {A : Submodule k (Matrix (Fin n) (Fin n) k)}
    (h : red n A) (i j : Fin n) :
    ∃ x ∈ A, ∀ y ∈ A, (x*y).trace = y i j := by
  classical
  let B : A →ₗ[k] Module.Dual k A :=
    { toFun := fun x =>
        { toFun := fun y => (x.val * y.val).trace
          map_add' := fun y z => by simp only [Submodule.coe_add, mul_add, Matrix.trace_add]
          map_smul' := fun c y => by
            simp only [Submodule.coe_smul_of_tower, Matrix.mul_smul, Matrix.trace_smul,
              RingHom.id_apply] }
      map_add' := by
        intro x y
        ext z
        change ((x.val+y.val) * z.val).trace =
          (x.val * z.val).trace + (y.val * z.val).trace
        rw [add_mul,Matrix.trace_add]
      map_smul' := by
        intro c x
        ext y
        change ((c • x.val) * y.val).trace = c • (x.val * y.val).trace
        rw [Matrix.smul_mul,Matrix.trace_smul] }
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine Subtype.ext (h.2.2 x.val x.property ?_)
    intro y hy
    exact LinearMap.congr_fun hx ⟨y,hy⟩
  have hsur : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finBasis k A).toDualEquiv.finrank_eq).mp hinj
  obtain ⟨x,hx⟩ := hsur ((Matrix.entryLinearMap k k i j).comp A.subtype)
  exact ⟨x.val,x.property,fun y hy => LinearMap.congr_fun hx ⟨y,hy⟩⟩

private theorem collect_fields {ι : Type} [Fintype ι]
    (F : Set (Subfield k)) (E : Subfield k) (hEF : E ∈ F)
    (hd : ∀ L ∈ F, ∀ M ∈ F, ∃ K ∈ F, L ≤ K ∧ M ≤ K)
    (L : ι → Subfield k) (hL : ∀ i, L i ∈ F) :
    ∃ K ∈ F, E ≤ K ∧ ∀ i, L i ≤ K := by
  classical
  have aux (S : Finset ι) : ∃ K ∈ F, E ≤ K ∧ ∀ i ∈ S, L i ≤ K := by
    induction S using Finset.induction_on with
    | empty => exact ⟨E,hEF,le_rfl,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨K,hK,he,hall⟩ := ih
      obtain ⟨M,hM,hKM,hLM⟩ := hd K hK (L i) (hL i)
      refine ⟨M,hM,he.trans hKM,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hLM
      · exact (hall j hj).trans hKM
  simpa using aux Finset.univ



theorem realize {k Γ J : Type} [Field k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group J] [TopologicalSpace J]
    (n : ℕ) (r : J →* Matrix (Fin n) (Fin n) k) (F : Set (Subfield k)) (E : Subfield k)
    (τ : Γ → k) (σ : Γ →* J) (hr : Topology.IsEmbedding r)
    (hτ : Continuous τ) (hE : ∀ x, τ x ∈ E) (hEF : E ∈ F)
    (hc : ∀ x : k, ∃ L ∈ F, x ∈ L)
    (hd : ∀ L ∈ F, ∀ M ∈ F, ∃ K ∈ F, L ≤ K ∧ M ≤ K)
    (hrd : red n (alg J n r (Set.range σ)))
    (ht : ∀ γ η, (r (σ γ) * r (σ η)).trace = τ (γ*η)) :
    Continuous σ ∧ ∃ L ∈ F, E ≤ L ∧ ∀ γ, coeff n L (r (σ γ)) := by
  classical
  have htr (x : Matrix (Fin n) (Fin n) k) (hx : x ∈ alg J n r (Set.range σ)) :
      Continuous (fun γ => (x * r (σ γ)).trace) ∧
      ∃ L ∈ F, ∀ γ, (x * r (σ γ)).trace ∈ L := by
    unfold alg at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,⟨δ,rfl⟩,rfl⟩ := hy
      simp_rw [ht]
      exact ⟨hτ.comp (continuous_const.mul continuous_id),E,hEF,fun γ => hE _⟩
    | zero =>
      simp only [zero_mul, Matrix.trace_zero]
      exact ⟨continuous_const,E,hEF,fun _ => E.zero_mem⟩
    | add x y _ _ ix iy =>
      obtain ⟨cx,L,hL,mx⟩ := ix
      obtain ⟨cy,M,hM,my⟩ := iy
      obtain ⟨K,hK,hLK,hMK⟩ := hd L hL M hM
      simp only [add_mul,Matrix.trace_add]
      exact ⟨cx.add cy,K,hK,fun γ => K.add_mem (hLK (mx γ)) (hMK (my γ))⟩
    | smul c x _ ix =>
      obtain ⟨cx,L,hL,mx⟩ := ix
      obtain ⟨M,hM,hcM⟩ := hc c
      obtain ⟨K,hK,hLK,hMK⟩ := hd L hL M hM
      simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
      exact ⟨continuous_const.mul cx,K,hK,fun γ => K.mul_mem (hMK hcM) (hLK (mx γ))⟩
  have entries (ij : Fin n × Fin n) :
      Continuous (fun γ => r (σ γ) ij.1 ij.2) ∧
      ∃ L ∈ F, ∀ γ, r (σ γ) ij.1 ij.2 ∈ L := by
    obtain ⟨x,hx,he⟩ := read_trace hrd ij.1 ij.2
    have he' (γ : Γ) : (x * r (σ γ)).trace = r (σ γ) ij.1 ij.2 :=
      he _ (Submodule.subset_span ⟨σ γ,⟨γ,rfl⟩,rfl⟩)
    simpa only [he'] using htr x hx
  refine ⟨hr.continuous_iff.mpr (continuous_matrix fun i j => (entries (i,j)).1),?_⟩
  choose L hL hcoeff using fun ij => (entries ij).2
  obtain ⟨K,hK,hEK,hle⟩ := collect_fields F E hEF hd L hL
  exact ⟨K,hK,hEK,fun γ i j => hle (i,j) (hcoeff (i,j) γ)⟩

end ExcLabel
end

section
namespace ExcLabel

private theorem matrix_closed {k : Type} [Field k] [TopologicalSpace k] [T2Space k]
    [IsTopologicalRing k] {n : ℕ} (A : Submodule k (Matrix (Fin n) (Fin n) k)) :
    IsClosed (A : Set (Matrix (Fin n) (Fin n) k)) := by
  obtain ⟨g, hg⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  let π := A.subtype.comp g
  have hπ : Continuous π := by
    have hfun : ⇑π = fun x => ∑ i, ∑ j, x i j • π (Matrix.single i j 1) := by
      funext x
      calc
        π x = π (∑ i, ∑ j, x i j • Matrix.single i j 1) := by
          simp only [Matrix.smul_single, smul_eq_mul, mul_one]
          exact congrArg π (Matrix.matrix_eq_sum_single x)
        _ = _ := by simp only [map_sum, map_smul]
    rw [hfun]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_id.matrix_elem i j).smul continuous_const
  have he : (A : Set (Matrix (Fin n) (Fin n) k)) = {x | π x = x} := by
    ext x
    constructor
    · intro hx
      have h : g x = ⟨x, hx⟩ := LinearMap.congr_fun hg ⟨x,hx⟩
      exact congrArg A.subtype h
    · intro hx
      change π x = x at hx
      rw [← hx]
      exact (g x).property
  rw [he]
  exact isClosed_eq hπ continuous_id

theorem target (k Γ W J H P Q V : Type) [Field k]
    [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group W] [TopologicalSpace W] [Group J] [Group H] [Group P] [Group Q]
    [TopologicalSpace J] [TopologicalSpace H] [IsTopologicalGroup H]
    (n m : ℕ) (r : J →* Matrix (Fin n) (Fin n) k)
    (t : H →* Matrix (Fin m) (Fin m) k)
    (F : Set (Subfield k)) (E : Subfield k)
    (p : J →* P) (q : H →* Q) (δ : Γ →* P) (δ' : W →* Q)
    (i : W →* Γ) (d : W → ℤ) (φ : V → W)
    (f : J → H) (a b : W →* H) (sat : V → J)
    (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k)
    (test : Set (H → k)) (c : J)
    (hr : Topology.IsEmbedding r) (hi : Continuous i) (hden : DenseRange i)
    (hsat : ∀ v, p (sat v) = δ (i (φ v)) ∧ ∀ u ∈ inv 1,
      ev 1 (fun _ => i (φ v)) u = u (fun _ => sat v))
    (hf : Continuous f) (hb : Continuous b)
    (hqb : ∀ w, q (b w) = δ' w) (hqf : ∀ x, q (f x) = 1)
    (htw : ∀ w x, (p x = δ (i w) → ∀ y, f (x*y) * b w = f x * b w * f y))
    (hc : ∀ w x, f x * b w = f (c ^ d w * x) * a w)
    (hbc : ∀ w, coeff m E (t (b w)))
    (hfc : ∀ L ∈ F, (E ≤ L → ∀ x, (coeff n L (r x) → coeff m L (t (f x)))))
    (hrb : red m (alg H m t (Set.range b)))
    (hpass : ∀ Z : Subgroup (J × H),
      ((∀ x ∈ Z, ∀ y ∈ Z, f (x.1*y.1) * x.2 = f x.1 * x.2 * f y.1) →
      red n (alg J n r (Prod.fst '' (Z : Set (J × H)))) →
      red m (alg H m t (Prod.snd '' (Z : Set (J × H)))) →
      red m (alg H m t ((fun x => f x.1 * x.2) '' (Z : Set (J × H))))))
    (htest : ∀ v, ∀ u ∈ test, ∃ j ∈ inv 1, ∀ x : J,
      (p x = δ (i (φ v)) → j (fun _ => x) = u (f x * b (φ v))))
    (σ : Γ →* J) (L : Subfield k) (hL : L ∈ F) (hEL : E ≤ L)
    (hcont : Continuous σ) (hs : ∀ γ, coeff n L (r (σ γ)) ∧ p (σ γ) = δ γ)
    (hred : red n (alg J n r (Set.range σ)))
    (hinv : ∀ l (y : Fin l → Γ), ∀ u ∈ inv l, u (fun j => σ (y j)) = ev l y u) :
    ∃ ρ : W →* H, Continuous ρ ∧ (∀ w, coeff m L (t (ρ w)) ∧ q (ρ w) = δ' w) ∧
      red m (alg H m t (Set.range ρ)) ∧ (∀ w, ρ w = f (c ^ d w * σ (i w)) * a w) ∧
      ∀ v, ∀ u ∈ test, u (ρ (φ v)) = u (f (c ^ d (φ v) * sat v) * a (φ v)) := by
  let ρ : W →* H := MonoidHom.mk' (fun w => f (σ (i w)) * b w) (by
    intro x y
    rw [map_mul, map_mul, map_mul, ← mul_assoc, htw x _ (hs (i x)).2, mul_assoc])
  have hρ (w : W) : ρ w = f (σ (i w)) * b w := rfl
  refine ⟨ρ, (hf.comp (hcont.comp hi)).mul hb, ?_, ?_, fun w => hc w _, ?_⟩
  · intro w
    rw [hρ, map_mul, map_mul, hqf, one_mul, hqb]
    refine ⟨?_, rfl⟩
    intro x y
    rw [Matrix.mul_apply]
    exact L.sum_mem fun j _ => L.mul_mem (hfc L hL hEL _ (hs (i w)).1 x j) (hEL (hbc w j y))
  · let D : W →* J × H := (σ.comp i).prod b
    have heq : alg J n r (Prod.fst '' (D.range : Set (J × H))) = alg J n r (Set.range σ) := by
      apply le_antisymm
      · apply Submodule.span_mono
        apply Set.image_mono
        rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨i w, rfl⟩
      · apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
        refine hden.induction_on (p := fun u => r (σ u) ∈
          alg J n r (Prod.fst '' (D.range : Set (J × H)))) γ ?_ ?_
        · exact (matrix_closed _).preimage (hr.continuous.comp hcont)
        · intro w
          exact Submodule.subset_span ⟨σ (i w), ⟨D w, ⟨w, rfl⟩, rfl⟩, rfl⟩
    have heqb : Prod.snd '' (D.range : Set (J × H)) = Set.range b := by
      exact (Set.range_comp Prod.snd D).symm
    have heqρ : (fun x => f x.1 * x.2) '' (D.range : Set (J × H)) = Set.range ρ := by
      exact (Set.range_comp (fun x : J × H => f x.1 * x.2) D).symm
    rw [← heqρ]
    apply hpass D.range
    · rintro _ ⟨w, rfl⟩ _ ⟨u, rfl⟩
      exact htw w _ (hs (i w)).2 (σ (i u))
    · rwa [heq]
    · rwa [heqb]
  · intro v u hu
    obtain ⟨j, hj, hjx⟩ := htest v u hu
    rw [hρ, ← hc, ← hjx _ (hs (i (φ v))).2, ← hjx _ (hsat v).1]
    exact (hinv 1 (fun _ => i (φ v)) j hj).trans ((hsat v).2 j hj)

end ExcLabel
end

theorem Conjectures.LanglandsBridges.CuspidalExcursionCharacterAndMatchingWeilLabel : (by
  classical
  exact
    ∀ (k G X I J₀ V₀ R : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
      [CommRing R] [Algebra k R] (Q₀ K : Subgroup G) (act : X → G → X)
      (d₀ : G → I → ℤ) (D : X → I → ℤ) (z : I → G) (N : ℕ) (ω : I → kˣ),
      let eval := fun (α : I → kˣ) (u : I → ℤ) => ∏ i, (α i) ^ (u i)
      let tw := fun (α : I → kˣ) (f : X → k) (x : X) =>
        ((eval α (D x))⁻¹).val * f x
      0 < N →
      (∀ x, act x 1 = x) →
      (∀ x g h, act (act x g) h = act x (g*h)) →
      (∀ g h i, d₀ (g*h) i = d₀ g i + d₀ h i) →
      (∀ i, Continuous (fun g => d₀ g i)) →
      (∀ g ∈ Q₀, ∀ i, d₀ g i = 0) →
      (∀ x g i, D (act x g) i = D x i + d₀ g i) →
      (∀ i g, z i * g = g * z i) →
      (∀ i j, d₀ (z i) j = if i = j then (N : ℤ) else 0) →
      IsOpen (K : Set G) → IsCompact (K : Set G) →
      ∀ (C P₀ L : Submodule k (X → k)) [FiniteDimensional k ↥L]
        (cosets : J₀ → Finset G) (δ₀ : J₀ → I → ℤ)
        (A : J₀ → Module.End k ↥P₀) (T : J₀ → Module.End k ↥L)
        (S : R →ₐ[k] Module.End k ↥L)
        (test₀ : V₀ → J₀) (sat₀ : V₀ → k),
        P₀ ≠ ⊥ → P₀ ≤ C →
        (∀ f ∈ P₀, ∀ g ∈ K, ∀ x, f (act x g) = f x) →
        (∀ f ∈ P₀, ∀ i x, f (act x (z i)) = (ω i).val * f x) →
        (∀ α, ∀ f ∈ C, tw α f ∈ C) →
        (∀ f, (f ∈ L ↔ f ∈ C ∧ (∀ g ∈ K, ∀ x, f (act x g) = f x) ∧
          ∀ i x, f (act x (z i)) = f x)) →
        (∀ j, ∀ g ∈ cosets j, d₀ g = δ₀ j) →
        (∀ j (f : ↥P₀) x, (A j f).val x = ∑ g ∈ cosets j, f.val (act x g)) →
        (∀ j (f : ↥L) x, (T j f).val x = ∑ g ∈ cosets j, f.val (act x g)) →
        (∀ r j, Commute (S r) (T j)) →
        (∀ v (f : ↥P₀), A (test₀ v) f = sat₀ v • f) →
        let intertwines := fun α (u : ↥P₀ →ₗ[k] ↥L) =>
          ∀ j f, T j (u f) = ((eval α (δ₀ j))⁻¹).val • u (A j f)
        let iso := fun α => Submodule.span k {x : ↥L |
          ∃ (u : ↥P₀ →ₗ[k] ↥L) (f : ↥P₀), intertwines α u ∧ x = u f}
        ∃ (α : I → kˣ) (θ : G →* kˣ) (u : ↥P₀ →ₗ[k] ↥L)
          (χ : R →ₐ[k] k) (e : ↥L),
          (∀ g, θ g = eval α (d₀ g)) ∧ IsOpen (θ.ker : Set G) ∧
          (∀ g ∈ Q₀, θ g = 1) ∧
          (∀ H : Subgroup G, (IsCompact (H : Set G) → ∀ g ∈ H, θ g = 1)) ∧
          (∀ i, θ (z i) = ω i) ∧
          Function.Injective u ∧ (∀ f, (u f).val = tw α f.val) ∧
          intertwines α u ∧ e ≠ 0 ∧ e ∈ iso α ∧
          (∀ r, S r e = χ r • e) ∧
          (∀ v, T (test₀ v) e = (((eval α (δ₀ (test₀ v)))⁻¹).val * sat₀ v) • e) ∧
          ∀ (Γ W J H P Q V : Type)
            [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
            [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
            [Group W] [TopologicalSpace W] [Group J] [Group H] [Group P] [Group Q]
            [TopologicalSpace J] [TopologicalSpace H] [IsTopologicalGroup H]
            (n m : ℕ) (r : J →* Matrix (Fin n) (Fin n) k)
            (t : H →* Matrix (Fin m) (Fin m) k),
            let alg := fun (G : Type) (l : ℕ) (u : G → Matrix (Fin l) (Fin l) k)
              (S : Set G) => Submodule.span k (u '' S)
            let red := fun (l : ℕ) (L : Submodule k (Matrix (Fin l) (Fin l) k)) =>
              1 ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, x*y ∈ L) ∧
              ∀ x ∈ L, ((∀ y ∈ L, (x*y).trace = 0) → x = 0)
            let coeff := fun (l : ℕ) (L : Subfield k) (x : Matrix (Fin l) (Fin l) k) =>
              ∀ i j, x i j ∈ L
            ∀ (F : Set (Subfield k)) (E : Subfield k)
              (p : J →* P) (q : H →* Q) (δ : Γ →* P) (δ' : W →* Q)
              (i : W →* Γ) (d : W → ℤ) (φ : V → W)
              (f : J → H) (central : (I → kˣ) →* J)
              (a b : W →* H) (sat : V → J)
              (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
              (ops : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → R)
              (τ : Γ → k) (test : Set (H → k)),
              let c := central α
              let ev := fun l y u => χ (ops l y u)
              E ∈ F → (∀ x : k, ∃ L ∈ F, x ∈ L) →
              (∀ L ∈ F, ∀ M ∈ F, ∃ K ∈ F, L ≤ K ∧ M ≤ K) →
              Topology.IsEmbedding r → Continuous t → Continuous i → DenseRange i →
              Continuous τ → (∀ x, τ x ∈ E) →
              (∀ l, ∀ u ∈ inv l, ∀ x : Fin l → J, ∀ g ∈ p.ker,
                u (fun j => g * x j * g⁻¹) = u x) →
              (∀ l (x y : Fin l → J),
                (red n (alg J n r (Set.range x)) → red n (alg J n r (Set.range y)) →
                 (∀ u ∈ inv l, u x = u y) →
                 ∃ g ∈ p.ker, ∀ j, g * x j * g⁻¹ = y j)) →
              (∀ U : Finset Γ, ∃ (S : Finset Γ) (x : Γ → J), U ⊆ S ∧
                red n (alg J n r (x '' (S : Set Γ))) ∧
                (∀ γ ∈ S, p (x γ) = δ γ) ∧
                (∀ γ ∈ S, ∀ η ∈ S, (r (x γ) * r (x η)).trace = τ (γ * η)) ∧
                (∀ γ ∈ S, ∀ η ∈ S, (γ * η ∈ S → x (γ * η) = x γ * x η)) ∧
                ∀ l (y : Fin l → Γ), ((∀ j, y j ∈ S) → ∀ u ∈ inv l,
                  u (fun j => x (y j)) = ev l y u)) →
              (∀ v, p (sat v) = δ (i (φ v)) ∧ ∀ u ∈ inv 1,
                ev 1 (fun _ => i (φ v)) u = u (fun _ => sat v)) →
              Continuous f → Continuous b →
              (∀ w, q (b w) = δ' w) → (∀ x, q (f x) = 1) →
              (∀ w x, (p x = δ (i w) → ∀ y, f (x*y) * b w = f x * b w * f y)) →
              (∀ w x, f x * b w = f (c ^ d w * x) * a w) →
              (∀ w, coeff m E (t (b w))) →
              (∀ L ∈ F, (E ≤ L → ∀ x, (coeff n L (r x) → coeff m L (t (f x))))) →
              red m (alg H m t (Set.range b)) →
              (∀ Z : Subgroup (J × H),
                ((∀ x ∈ Z, ∀ y ∈ Z, f (x.1*y.1) * x.2 = f x.1 * x.2 * f y.1) →
                red n (alg J n r (Prod.fst '' (Z : Set (J × H)))) →
                red m (alg H m t (Prod.snd '' (Z : Set (J × H)))) →
                red m (alg H m t ((fun x => f x.1 * x.2) '' (Z : Set (J × H)))))) →
              (∀ v, ∀ u ∈ test, ∃ j ∈ inv 1, ∀ x : J,
                (p x = δ (i (φ v)) → j (fun _ => x) = u (f x * b (φ v)))) →
              ∃ (σ : Γ →* J) (ρ : W →* H) (L : Subfield k), L ∈ F ∧
                Continuous σ ∧ Continuous ρ ∧
                (∀ γ, coeff n L (r (σ γ)) ∧ p (σ γ) = δ γ) ∧
                (∀ w, coeff m L (t (ρ w)) ∧ q (ρ w) = δ' w) ∧
                red n (alg J n r (Set.range σ)) ∧ red m (alg H m t (Set.range ρ)) ∧
                (∀ l (y : Fin l → Γ), ∀ u ∈ inv l, u (fun j => σ (y j)) = ev l y u) ∧
                (∀ w, ρ w = f (c ^ d w * σ (i w)) * a w) ∧
                ∀ v, ∀ u ∈ test, u (ρ (φ v)) = u (f (c ^ d (φ v) * sat v) * a (φ v))) := by
  classical
  intro k G X I J₀ V₀ R _ _ _ _ _ _ _ _ _ Q₀ K act d₀ D z N ω eval tw
    hN h1 hmul hd hdc hq hD hz hz' ho hk C P₀ L _ cosets δ₀ A T S test₀ sat₀
    hp hpC hK hcen htw hL hcos hA hT hcomm hsat intertwines iso
  obtain ⟨α,θ,u,hθ,hopen,hQ,hcompact,hcentre,hu,hutw,hi⟩ :=
    ExcLabel.twist k G X I J₀ V₀ R Q₀ K act d₀ D z N ω hN h1 hmul hd hdc hq hD hz hz' ho hk
      C P₀ L cosets δ₀ A T S test₀ sat₀ hp hpC hK hcen htw hL hcos hA hT hcomm hsat
  obtain ⟨χ,e,he,heiso,hχ,heT⟩ :=
    ExcLabel.eigen k G X I J₀ V₀ R Q₀ K act d₀ D z N ω hN h1 hmul hd hdc hq hD hz hz' ho hk
      C P₀ L cosets δ₀ A T S test₀ sat₀ hp hpC hK hcen htw hL hcos hA hT hcomm hsat α u hu hi
  refine ⟨α,θ,u,χ,e,hθ,hopen,hQ,hcompact,hcentre,hu,hutw,hi,he,heiso,hχ,heT,?_⟩
  intro Γ W J H P Q V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n m r t alg red coeff F E
    p q δ δ' i d φ f central a b sat inv ops τ test c ev hEF hc hdF hr _ht hci hden hτ hE
    hinv hsep htab hsat' hf hb hqb hqf htw' hcent hbc hfc hrb hpass htest
  obtain ⟨σ,hσ,hred,htrace,hσinv⟩ :=
    ExcLabel.glue r p δ τ inv ev hr.injective hinv hsep htab
  obtain ⟨hcont,L',hL',hEL,hcoeff⟩ :=
    ExcLabel.realize n r F E τ σ hr hτ hE hEF hc hdF hred htrace
  have hs (γ : Γ) : coeff n L' (r (σ γ)) ∧ p (σ γ) = δ γ := ⟨hcoeff γ,hσ γ⟩
  obtain ⟨ρ,hct,hρ,hrr,heq,htest'⟩ :=
    ExcLabel.target k Γ W J H P Q V n m r t F E p q δ δ' i d φ f a b sat inv ev test c
      hr hci hden hsat' hf hb hqb hqf htw' hcent hbc hfc hrb hpass htest σ L' hL' hEL
      hcont hs hred hσinv
  exact ⟨σ,ρ,L',hL',hcont,hct,hs,hρ,hred,hrr,hσinv,heq,htest'⟩
