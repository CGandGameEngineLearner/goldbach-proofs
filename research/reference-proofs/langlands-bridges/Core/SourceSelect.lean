import Mathlib

namespace SingleSupport

-- Extremize the first surviving parabolic, the degree and the leading support
-- among lifts whose annihilator still kills the given nonzero vector.
theorem select {R E X : Type} [Ring R] [Algebra ℂ R]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
    {n : ℕ} {I : Fin n → Type} {Y : ∀ p, I p → Type}
    [∀ p i, AddCommGroup (Y p i)] [∀ p i, Module ℂ (Y p i)]
    (ρ : R →ₐ[ℂ] Module.End ℂ E) (π : R →ₐ[ℂ] Module.End ℂ X)
    (ct : ∀ p i, ℕ → E →ₗ[ℂ] Y p i)
    (α : ∀ p i, R →ₐ[ℂ] Module.End ℂ (Y p i)) :
    let low := fun p (f : E) => ∀ a, (a < p → ∀ i m, ct a i m f = 0)
    let top := fun p d (f : E) => ∀ i m, (d < m → ct p i m f = 0)
    let ok := fun (f : E) (x : X) => x ≠ 0 ∧ ∀ b, (ρ b f = 0 → π b x = 0)
    (∀ f, ((∀ p i m, ct p i m f = 0) → f = 0)) →
    (∀ p f, (low p f → ∃ d : ℕ, ∃ S : Finset (I p), top p d f ∧
      ∀ i m, (i ∉ S → ct p i m f = 0))) →
    (∀ p f d, (low p f → top p d f → ∀ b : R,
      low p (ρ b f) ∧ top p d (ρ b f) ∧
      ∀ i, ct p i d (ρ b f) = α p i b (ct p i d f))) →
    (∃ f x, ok f x) →
    ∃ p, ∃ (i : I p) (y : Y p i) (x : X), x ≠ 0 ∧ ∀ b, (α p i b y = 0 → π b x = 0) := by
  classical
  intro low top ok detect finite action init
  have first (f : E) (x : X) (hx : ok f x) :
      ∃ p, low p f ∧ ∃ i m, ct p i m f ≠ 0 := by
    let S := Finset.univ.filter fun p => ∃ i m, ct p i m f ≠ 0
    have hn : S.Nonempty := by
      by_contra h
      have hz : f = 0 := by
        apply detect
        intro p i m
        by_contra hne
        exact h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, m, hne⟩⟩
      apply hx.1
      simpa using hx.2 1 (by rw [hz, map_zero])
    obtain ⟨p, hp, hm⟩ := Finset.exists_min_image S id hn
    refine ⟨p, ?_, (Finset.mem_filter.mp hp).2⟩
    intro a ha i m
    by_contra hne
    exact (not_le.mpr ha) (hm a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, m, hne⟩))
  let F := Finset.univ.filter fun p => ∃ f x, ok f x ∧ low p f
  have hn : F.Nonempty := by
    obtain ⟨f, x, hx⟩ := init
    obtain ⟨p, hp, _⟩ := first f x hx
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, x, hx, hp⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image F id hn
  have survives (f : E) (x : X) (hx : ok f x) (hl : low p f) :
      ∃ i m, ct p i m f ≠ 0 := by
    obtain ⟨a, ha, i, m, hm⟩ := first f x hx
    have hap : a ≤ p := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, x, hx, ha⟩)
    have he := hap.eq_or_lt.resolve_right (fun h => hm (hl a h i m))
    subst a
    exact ⟨i, m, hm⟩
  let D := fun d => ∃ f x, ok f x ∧ low p f ∧ top p d f
  have hd : ∃ d, D d := by
    obtain ⟨f, x, hx, hl⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨d, _, ht, _⟩ := finite p f hl
    exact ⟨d, f, x, hx, hl, ht⟩
  let d := Nat.find hd
  let size := fun k => ∃ (f : E) (x : X) (S : Finset (I p)),
    ok f x ∧ low p f ∧ top p d f ∧ (∀ i, i ∉ S → ct p i d f = 0) ∧ S.card = k
  have hs : ∃ k, size k := by
    obtain ⟨f, x, hx, hl, ht⟩ := Nat.find_spec hd
    obtain ⟨_, S, _, hS⟩ := finite p f hl
    exact ⟨S.card, f, x, S, hx, hl, ht, fun i => hS i d, rfl⟩
  obtain ⟨f, x, S, hx, hl, ht, hS, hc⟩ := Nat.find_spec hs
  have hnS : S.Nonempty := by
    by_contra h
    have hz (i : I p) : ct p i d f = 0 := hS i (fun hi => h ⟨i, hi⟩)
    obtain ⟨i, m, hm⟩ := survives f x hx hl
    have hmd : m < d := by
      rcases lt_trichotomy m d with h | h | h
      · exact h
      · exact (hm (h.symm ▸ hz i)).elim
      · exact (hm (ht i m h)).elim
    have hsmall : D (d-1) := by
      refine ⟨f, x, hx, hl, ?_⟩
      intro j l h
      by_cases he : l = d
      · exact he.symm ▸ hz j
      · exact ht j l (by omega)
    exact Nat.find_min hd (show d-1 < d by omega) hsmall
  obtain ⟨i, hi⟩ := hnS
  refine ⟨p, i, ct p i d f, x, hx.1, ?_⟩
  intro b hb
  by_contra hbx
  have hx' : ok (ρ b f) (π b x) := by
    refine ⟨hbx, ?_⟩
    intro a ha
    have h := hx.2 (a*b) (by rw [map_mul]; exact ha)
    rw [map_mul] at h
    exact h
  obtain ⟨hl', ht', hact⟩ := action p f d hl ht b
  have hsmall : size (S.erase i).card := by
    refine ⟨ρ b f, π b x, S.erase i, hx', hl', ht', ?_, rfl⟩
    intro j hj
    rw [hact]
    by_cases he : j = i
    · subst j
      exact hb
    · rw [hS j (fun h => hj (Finset.mem_erase.mpr ⟨he, h⟩)), map_zero]
  exact Nat.find_min hs (hc ▸ Finset.card_erase_lt_of_mem hi) hsmall

theorem central {M C : Type} [Group M] [AddCommGroup C] [Module ℂ C]
    (σ : M →* Module.End ℂ C) (D : Set (Module.End ℂ C)) (hne : Nontrivial C)
    (simple : ∀ S : Submodule ℂ C,
      ((∀ h, ∀ u ∈ S, σ h u ∈ S) ∧ (∀ a ∈ D, ∀ u ∈ S, a u ∈ S)) → S = ⊥ ∨ S = ⊤)
    (finite : ∀ x : C, Set.Finite {y | ∃ h ∈ Subgroup.center M, σ h x = y})
    (comm : ∀ h ∈ Subgroup.center M, ∀ a ∈ D, Commute (σ h) a) :
    ∃ χ : ↥(Subgroup.center M) →* ℂˣ, Set.Finite (Set.range χ) ∧
      ∀ h : ↥(Subgroup.center M), ∀ v, σ h.val v = (χ h : ℂ) • v := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : C)
  let O := {y | ∃ h ∈ Subgroup.center M, σ h x = y}
  let W := Submodule.span ℂ O
  have hxW : x ∈ W := Submodule.subset_span ⟨1, (Subgroup.center M).one_mem, by simp⟩
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
    ((Submodule.ne_bot_iff W).mpr ⟨x, hxW, hx⟩)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite x)
  -- Only the orbit span is finite dimensional. A single eigenvector in it
  -- gives a nonzero stable eigenspace in the full representation.
  have scalar (h : ↥(Subgroup.center M)) : ∃ z : ℂ, ∀ v, σ h.val v = z • v := by
    have acts : ∀ u ∈ W, σ h.val u ∈ W := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, hg, rfl⟩ := hy
        exact Submodule.subset_span ⟨h.val*g, (Subgroup.center M).mul_mem h.property hg,
          by rw [map_mul, mul_apply_eq_comp]⟩
      | zero => rw [map_zero]; exact W.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
      | smul a b _ hb => rw [map_smul]; exact W.smul_mem a hb
    let F : Module.End ℂ W := (σ h.val).restrict acts
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue F
    obtain ⟨u, hu⟩ := hz.exists_hasEigenvector
    let S := Module.End.eigenspace (σ h.val) z
    have mem : u.val ∈ S := Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val hu.apply_eq_smul)
    have ne : S ≠ ⊥ := (Submodule.ne_bot_iff S).mpr
      ⟨u.val, mem, fun e => hu.2 (Subtype.ext e)⟩
    have preserve (a : Module.End ℂ C) (ha : Commute (σ h.val) a) :
        ∀ v ∈ S, a v ∈ S := by
      intro v hv
      apply Module.End.mem_eigenspace_iff.mpr
      rw [← mul_apply_eq_comp, ha.eq, mul_apply_eq_comp,
        Module.End.mem_eigenspace_iff.mp hv, map_smul]
    have eq : S = ⊤ := by
      apply Or.resolve_left (simple S ?_) ne
      refine ⟨?_, fun a ha => preserve a (comm h.val h.property a ha)⟩
      intro g
      apply preserve
      change σ h.val * σ g = σ g * σ h.val
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp h.property g]
    exact ⟨z, fun v => Module.End.mem_eigenspace_iff.mp
      (show v ∈ S by rw [eq]; exact Submodule.mem_top)⟩
  choose z hz using scalar
  have nz (h : ↥(Subgroup.center M)) : z h ≠ 0 := by
    intro he
    apply hx
    calc
      x = σ (h.val⁻¹ * h.val) x := by simp
      _ = 0 := by rw [map_mul, mul_apply_eq_comp, hz h, he, zero_smul, map_zero]
  let χ : ↥(Subgroup.center M) →* ℂˣ :=
    { toFun := fun h => Units.mk0 (z h) (nz h)
      map_one' := by
        apply Units.ext
        change z 1 = 1
        apply smul_left_injective ℂ hx
        change z 1 • x = (1 : ℂ) • x
        rw [← hz, one_smul]
        simp
      map_mul' := by
        intro g h
        apply Units.ext
        change z (g*h) = z g * z h
        apply smul_left_injective ℂ hx
        change z (g*h) • x = (z g * z h) • x
        rw [← hz, mul_smul, ← hz g, ← hz h]
        change σ (g.val*h.val) x = _
        rw [map_mul, mul_apply_eq_comp] }
  refine ⟨χ, ?_, hz⟩
  let f : ℂˣ → C := fun u => (u : ℂ) • x
  have inj : Function.Injective f := fun _ _ he => Units.ext (smul_left_injective ℂ hx he)
  apply ((finite x).preimage inj.injOn).subset
  rintro _ ⟨h, rfl⟩
  exact ⟨h.val, h.property, hz h x⟩

-- The orbit maps out of R are linear. Kernel inclusion descends one along the other.
theorem quotient {R X Y : Type} [Ring R] [Algebra ℂ R]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (α : R →ₐ[ℂ] Module.End ℂ Y) (π : R →ₐ[ℂ] Module.End ℂ X)
    (y : Y) (x : X) (hker : ∀ b, α b y = 0 → π b x = 0)
    (hs : ∀ z : X, ∃ b, π b x = z) :
    ∃ (W : Submodule ℂ Y) (Q : ↥W →ₗ[ℂ] X),
      W = Submodule.span ℂ (Set.range fun b => α b y) ∧
      Function.Surjective Q ∧
      (∀ b, ∀ u : ↥W, ∃ w : ↥W, w.val = α b u.val ∧ Q w = π b (Q u)) := by
  classical
  let F : R →ₗ[ℂ] Y :=
    { toFun := fun b => α b y
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun a b => by rw [map_smul]; rfl }
  let G : R →ₗ[ℂ] X :=
    { toFun := fun b => π b x
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun a b => by rw [map_smul]; rfl }
  have well (a b : R) (h : F a = F b) : G a = G b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hker
    change F (a-b) = 0
    rw [map_sub, h, sub_self]
  have lift (u : F.range) : ∃ b, F b = u.val := u.property
  choose t ht using lift
  let Q : F.range →ₗ[ℂ] X :=
    { toFun := fun u => G (t u)
      map_add' := by
        intro u v
        rw [← map_add]
        apply well
        rw [ht, map_add, ht, ht]
        rfl
      map_smul' := by
        intro a u
        change G (t (a • u)) = a • G (t u)
        rw [← map_smul]
        apply well
        rw [ht, map_smul, ht]
        rfl }
  have hQ (b : R) : Q (F.rangeRestrict b) = G b := well _ _ (ht _)
  refine ⟨F.range, Q, (Submodule.span_eq F.range).symm, ?_, ?_⟩
  · intro z
    obtain ⟨b, hb⟩ := hs z
    exact ⟨F.rangeRestrict b, (hQ b).trans hb⟩
  · intro b u
    refine ⟨F.rangeRestrict (b * t u), ?_, ?_⟩
    · change α (b * t u) y = α b u.val
      rw [map_mul, mul_apply_eq_comp]
      exact congrArg (α b) (ht u)
    · rw [hQ]
      change π (b * t u) x = π b (π (t u) x)
      rw [map_mul, mul_apply_eq_comp]

end SingleSupport

theorem Conjectures.LanglandsBridges.SingleCuspidalSupportAndAllSphericalPlaces : (by
  classical
  exact
    ∀ (R E X V T G : Type) [Ring R] [Algebra ℂ R]
      [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X] [Group G]
      (n : ℕ) (ff : Prop) (I : Fin n → Type) (r : Fin n → ℕ)
      (M : Fin n → Type) [∀ p, Group (M p)]
      (A : ∀ p, Subgroup (M p)) (K : ∀ p, V → Subgroup (M p))
      (L : ∀ p, (Fin (r p) → ℂ) ≃ₗ[ℂ] (Fin (r p) → ℂ))
      (coord ht : ∀ p, M p → Fin (r p) → ℂ)
      (C Y : ∀ p, I p → Type)
      [∀ p i, NormedAddCommGroup (C p i)] [∀ p i, InnerProductSpace ℂ (C p i)]
      [∀ p i, AddCommGroup (Y p i)] [∀ p i, Module ℂ (Y p i)]
      (ρ : R →ₐ[ℂ] Module.End ℂ E) (π : R →ₐ[ℂ] Module.End ℂ X)
      (σ : ∀ p i, M p →* Module.End ℂ (C p i))
      (infAct : ∀ p i, Set (Module.End ℂ (C p i)))
      (α : ∀ p, I p → Fin (r p) → ℂ)
      (ind : ∀ p i, (Fin (r p) → ℂ) → R →ₐ[ℂ] Module.End ℂ (Y p i))
      (ct : ∀ p i, ℕ → E →ₗ[ℂ] Y p i)
      (test : V → T → G → ℂ) (s : V → G) (θ : V → MulAut G)
      (q : V → ℕ) (z : ∀ p, Fin (r p) → (ℂˣ →* G))
      (t : ∀ p, I p → V → G) (e : V → R) (H : V → T → R)
      (semi : V → Set G)
      (b : Fin n → V → T → ℕ)
      (rep : ∀ p v a, Fin (b p v a) → M p)
      (term : ∀ p, I p → ∀ v a, Fin (b p v a) → ℂ)
      (leviOp : ∀ p i v a, Fin (b p v a) → Module.End ℂ (C p i))
      (J : Type) (ev : ∀ p i, V → J → Y p i →ₗ[ℂ] C p i),
      let low := fun p (f : E) => ∀ a, (a < p → ∀ i m, ct a i m f = 0)
      let top := fun p d (f : E) => ∀ i m, (d < m → ct p i m f = 0)
      let model := fun {Y : Type} [AddCommGroup Y] [Module ℂ Y]
          (a : R →ₐ[ℂ] Module.End ℂ Y) (y : Y) (x : X) =>
        x ≠ 0 ∧ ∀ b, (a b y = 0 → π b x = 0)
      let mult := fun p (c : Fin (r p) → ℂ) v =>
        (List.ofFn fun j => z p j (Units.mk0
          (Complex.exp (-((Real.log (q v : ℝ) : ℝ) : ℂ) * c j)) (Complex.exp_ne_zero _))).prod
      let nu := fun p (c : Fin (r p) → ℂ) (h : M p) =>
        Complex.exp (∑ j, c j * ht p h j)
      let inv := fun p i v (u : C p i) => ∀ h ∈ K p v, σ p i h u = u
      let stable := fun p i (S : Submodule ℂ (C p i)) =>
        (∀ h, ∀ u ∈ S, σ p i h u ∈ S) ∧ (∀ a ∈ infAct p i, ∀ u ∈ S, a u ∈ S)
      let cusp := fun p (i : I p) =>
        (∀ h u w, inner ℂ (σ p i h u) (σ p i h w) = inner ℂ u w) ∧
        (∀ a ∈ infAct p i, ∀ u w, inner ℂ (a u) w + inner ℂ u (a w) = 0) ∧
        (∀ h ∈ A p, ∀ u, σ p i h u = u) ∧
        ∀ S, (stable p i S → S = ⊥ ∨ S = ⊤)
      let cen := fun p => Subgroup.center (M p)
      (∀ p (c : Fin (r p) → ℂ), ∀ h ∈ A p, (∑ j, c j * ht p h j) =
        ∑ j, (L p c) j * coord p h j) →
      (∀ p i, Nontrivial (C p i) ∧ cusp p i) →
      (∀ p i, (ff → ∀ x : C p i, Set.Finite {y | ∃ h ∈ cen p, σ p i h x = y})) →
      (∀ p i, (ff → ∀ h ∈ cen p, ∀ a ∈ infAct p i, Commute (σ p i h) a)) →
      (∀ p, ∀ h : M p, ∀ a ∈ A p, h*a = a*h) →
      (∀ f, ((∀ p i m, ct p i m f = 0) → f = 0)) →
      (∀ p f, (low p f →
        ∃ d : ℕ, ∃ S : Finset (I p), top p d f ∧
          ∀ i m, (i ∉ S → ct p i m f = 0))) →
      (∀ p f d, (low p f → top p d f → ∀ b : R,
        low p (ρ b f) ∧ top p d (ρ b f) ∧
        ∀ i c, (L p c = α p i →
          ct p i d (ρ b f) = ind p i c b (ct p i d f)))) →
      (∀ x : X, (x ≠ 0 → ∀ y : X, ∃ b, π b x = y)) →
      (∃ (f : E) (x : X), model ρ f x) →
      (∀ v, 1 < q v ∧ e v * e v = e v ∧ s v ∈ semi v ∧
        (∀ a ∈ semi v, ∀ b ∈ semi v, ((∀ j, test v j a = test v j b) →
          ∃ h, a = h * b * (θ v h)⁻¹))) →
      (∀ v, ∃ x : X, x ≠ 0 ∧ π (e v) x = x ∧
        ∀ j, π (H v j) x = test v j (s v) • x) →
      (∀ p i v, ∀ w : C p i, (inv p i v w → ∀ a j,
        leviOp p i v a j w = term p i v a j • w)) →
      (∀ p i c v, mult p c v * t p i v ∈ semi v ∧
        ∀ a, test v a (mult p c v * t p i v) =
          ∑ j, nu p c (rep p v a j) * term p i v a j) →
      (∀ p i c v, ∀ y : Y p i, (ind p i c (e v) y = y →
        ((∀ j, ev p i v j y = 0) → y = 0) ∧
        (∀ j, inv p i v (ev p i v j y)) ∧
        (∀ a, ind p i c (e v) (ind p i c (H v a) y) = ind p i c (H v a) y ∧
          ∀ j, ev p i v j (ind p i c (H v a) y) =
            ∑ m, nu p c (rep p v a m) • leviOp p i v a m (ev p i v j y)))) →
      ∃ p, ∃ (i : I p) (c : Fin (r p) → ℂ) (y : Y p i) (x : X),
        L p c = α p i ∧ (∀ h ∈ A p,
          nu p c h = Complex.exp (∑ j, α p i j * coord p h j)) ∧
        cusp p i ∧
        (ff → ∃ χ : ↥(cen p) →* ℂˣ, Set.Finite (Set.range χ) ∧
          ∀ h : ↥(cen p), ∀ v, σ p i h.val v = (χ h : ℂ) • v) ∧
        model (ind p i c) y x ∧
        (∃ (W : Submodule ℂ (Y p i)) (Q : ↥W →ₗ[ℂ] X),
          W = Submodule.span ℂ (Set.range fun b => ind p i c b y) ∧
          Function.Surjective Q ∧
          (∀ b, ∀ u : ↥W, ∃ w : ↥W, w.val = ind p i c b u.val ∧ Q w = π b (Q u))) ∧
        (∀ v,
          (∃ w : C p i, w ≠ 0 ∧ inv p i v w) ∧
          ∃ h : G, s v = h * (mult p c v * t p i v) * (θ v h)⁻¹)) := by
  classical
  intro R E X V T G _ _ _ _ _ _ _ n ff I r M _ A K L coord ht C Y _ _ _ _ ρ π σ infAct
    α ind ct test s θ q z t e H semi b rep term leviOp J ev
    low top model mult nu inv stable cusp cen
    hcoord hcusp hfinite hcomm _hA hdetect hbound hact hsimple hstart
    hsemi hsph hlevi htest hev
  let exponent (p : Fin n) (i : I p) := (L p).symm (α p i)
  have hexp (p : Fin n) (i : I p) : L p (exponent p i) = α p i :=
    (L p).apply_symm_apply _
  let action (p : Fin n) (i : I p) := ind p i (exponent p i)
  have leading (p : Fin n) (f : E) (d : ℕ) (hl : low p f) (ht' : top p d f) (a : R) :
      low p (ρ a f) ∧ top p d (ρ a f) ∧
        ∀ i, ct p i d (ρ a f) = action p i a (ct p i d f) := by
    obtain ⟨hl', ht'', h⟩ := hact p f d hl ht' a
    exact ⟨hl', ht'', fun i => h i _ (hexp p i)⟩
  obtain ⟨p, i, y, x, hx, hker⟩ := SingleSupport.select ρ π ct action
    hdetect hbound leading hstart
  let c := exponent p i
  have hm : model (ind p i c) y x := ⟨hx, hker⟩
  obtain ⟨hn, hc⟩ := hcusp p i
  refine ⟨p, i, c, y, x, hexp p i, ?_, hc, ?_, hm,
    SingleSupport.quotient (ind p i c) π y x hker (hsimple x hx), ?_⟩
  · intro h ha
    unfold nu
    rw [hcoord p c h ha, show L p c = α p i from hexp p i]
  · intro hff
    exact SingleSupport.central (σ p i) (infAct p i) hn hc.2.2.2
      (hfinite p i hff) (hcomm p i hff)
  -- Only the lifting operator changes with the place. The inducing datum is fixed.
  · intro v
    obtain ⟨_, he, hs, sep⟩ := hsemi v
    obtain ⟨x', hx', hex', heig⟩ := hsph v
    obtain ⟨d, hd⟩ := hsimple x hx x'
    let a := e v * d
    let τ := ind p i c
    let y' := τ a y
    have ha : π a x = x' := by
      unfold a
      rw [map_mul, mul_apply_eq_comp, hd, hex']
    have hy : y' ≠ 0 := fun h => hx' (ha.symm.trans (hm.2 a h))
    have hyfix : τ (e v) y' = y' := by
      change τ (e v) (τ (e v * d) y) = τ (e v * d) y
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, he]
    obtain ⟨detect, fixed, formula⟩ := hev p i c v y' hyfix
    have hnz : ∃ j, ev p i v j y' ≠ 0 := by
      by_contra! h
      exact hy (detect h)
    obtain ⟨j, hj⟩ := hnz
    obtain ⟨hsemi', htest'⟩ := htest p i c v
    refine ⟨⟨_, hj, fixed j⟩, sep _ hs _ hsemi' ?_⟩
    intro l
    let eigenvalue := test v l (mult p c v * t p i v)
    obtain ⟨preserve, evaluate⟩ := formula l
    have eigen : τ (H v l) y' = eigenvalue • y' := by
      apply sub_eq_zero.mp
      have fixed' : τ (e v) (τ (H v l) y' - eigenvalue • y') = τ (H v l) y' - eigenvalue • y' := by
        rw [map_sub, map_smul, hyfix]
        exact congrArg (fun u => u - eigenvalue • y') preserve
      apply (hev p i c v _ fixed').1
      intro j'
      rw [map_sub, map_smul, sub_eq_zero]
      unfold τ eigenvalue
      rw [evaluate, htest', Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hlevi p i v _ (fixed j') l m, mul_smul]
    have annihilate : τ (H v l * a - eigenvalue • a) y = 0 := by
      rw [map_sub, map_mul, map_smul, LinearMap.sub_apply, mul_apply_eq_comp,
        LinearMap.smul_apply]
      exact sub_eq_zero.mpr eigen
    have h := hm.2 _ annihilate
    rw [map_sub, map_mul, map_smul, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, ha, heig, sub_eq_zero] at h
    exact smul_left_injective ℂ hx' h
