import Mathlib

private theorem mpFinite {I A C : Type} [Finite A] (f : I → A → C)
    (h : ∀ a, (Set.range fun i => f i a).Finite) : (Set.range f).Finite := by
  classical
  letI : ∀ a, Fintype (Set.range fun i => f i a) := fun a => (h a).fintype
  letI := Fintype.ofFinite A
  exact (Set.finite_range (fun p : (∀ a, Set.range fun i => f i a) =>
    fun a => (p a).val)).subset (by rintro _ ⟨i,rfl⟩; exact ⟨fun a => ⟨_,i,rfl⟩,rfl⟩)

private theorem mpOrbit {E H V : Type} [Field E] [Group H] [AddCommGroup V] [Module E V]
    (K : Subgroup H) (τ : Representation E K V)
    (hd : ∀ g : H, ∃ S : Finset H, ∀ k : K, ∃ s ∈ S, g * k.val * s⁻¹ ∈ K)
    (ht : (Set.range τ).Finite) (f : H → V)
    (hf : ∀ k : K, ∀ x : H, f (k.val * x) = τ k (f x))
    (hs : ∃ S : Finset H, ∀ x, f x ≠ 0 → ∃ s ∈ S, x * s⁻¹ ∈ K) :
    (Set.range fun k : K => fun x : H => f (x * k.val)).Finite := by
  classical
  obtain ⟨S,hS⟩ := hs
  choose T hT using hd
  let U := S.biUnion T
  have cover (k : K) (x : H) (hx : f (x * k.val) ≠ 0) : ∃ t ∈ U, x * t⁻¹ ∈ K := by
    obtain ⟨s,hs',hm⟩ := hS _ hx
    obtain ⟨t,ht',hn⟩ := hT s k⁻¹
    refine ⟨t,Finset.mem_biUnion.mpr ⟨s,hs',ht'⟩,?_⟩
    simpa only [Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using K.mul_mem hm hn
  have fr : (Set.range f).Finite := by
    refine (((ht.prod S.finite_toSet).image (fun p => p.1 (f p.2))).insert 0).subset ?_
    rintro _ ⟨x,rfl⟩
    by_cases z : f x = 0
    · exact Or.inl z
    obtain ⟨s,hs',hm⟩ := hS x z
    refine Or.inr ⟨(τ ⟨_,hm⟩,s),⟨⟨_,rfl⟩,hs'⟩,?_⟩
    simpa using (hf ⟨_,hm⟩ s).symm
  let r := fun k : K => fun t : U => f (t.val * k.val)
  have hr := mpFinite r (fun _ => fr.subset (by rintro _ ⟨k,rfl⟩; exact ⟨_,rfl⟩))
  letI := hr.fintype
  let rep : Set.range r → K := fun p => p.property.choose
  have eq (k l : K) (h : r k = r l) (x : H) (hx : f (x * k.val) ≠ 0) :
      f (x * k.val) = f (x * l.val) := by
    obtain ⟨t,ht',hm⟩ := cover k x hx
    have a (j : K) : f (x * j.val) = τ ⟨_,hm⟩ (r j ⟨t,ht'⟩) := by
      simpa [r,mul_assoc] using hf ⟨_,hm⟩ (t * j.val)
    rw [a k,a l,h]
  refine (Set.finite_range (fun p : Set.range r => fun x => f (x * (rep p).val))).subset ?_
  rintro _ ⟨k,rfl⟩
  let p : Set.range r := ⟨_,k,rfl⟩
  have h : r (rep p) = r k := p.property.choose_spec
  refine ⟨p,funext fun x => ?_⟩
  by_cases z : f (x * k.val) = 0
  · by_cases w : f (x * (rep p).val) = 0
    · exact w.trans z.symm
    exact eq _ _ h x w
  exact (eq _ _ h.symm x z).symm

private theorem mpLift {E H V : Type} [Field E] [CharZero E] [Group H]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (K : Subgroup H) (τ : Representation E K V) (Y : Submodule E (H → V))
    (stable : ∀ k : K, ∀ f ∈ Y, (fun x => f (x * k.val)) ∈ Y)
    (cov : ∀ f ∈ Y, ∀ k : K, ∀ x : H, f (k.val * x) = τ k (f x))
    (finite : ∀ f ∈ Y, (Set.range fun k : K => fun x : H => f (x * k.val)).Finite)
    (ht : (Set.range τ).Finite) (sur : ∀ v : V, ∃ f ∈ Y, f 1 = v)
    (out : ∀ g : H, g ∉ K → ∀ T : Module.End E V,
      (∀ k l : K, g * k.val = l.val * g → T * τ k = τ l * T) → T = 0) :
    ∀ v : V, ∃ f ∈ Y, f 1 = v ∧ ∀ x, x ∉ K → f x = 0 := by
  classical
  let ev : Y →ₗ[E] V := (LinearMap.proj 1).comp Y.subtype
  have hev : Function.Surjective ev := by
    intro v
    obtain ⟨f,hf,h⟩ := sur v
    exact ⟨⟨f,hf⟩,h⟩
  obtain ⟨s,hs⟩ := ev.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hev)
  let L := Y.subtype.comp s
  have hL (v : V) : L v 1 = v := DFunLike.congr_fun hs v
  let R (k : K) : Module.End E (H → V) :=
    { toFun := fun f x => f (x * k.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let A (k : K) (u : V →ₗ[E] (H → V)) := (R k).comp (u.comp (τ k⁻¹))
  let F (k : K) := A k L
  let β := Module.finBasis E V
  let q (k : K) := fun i => F k (β i)
  have fq : (Set.range q).Finite := by
    apply mpFinite
    intro i
    refine (ht.biUnion (fun T _ => finite (L (T (β i))) (s _).property)).subset ?_
    rintro _ ⟨k,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨τ k⁻¹,⟨_,rfl⟩,k,rfl⟩
  have ff : (Set.range F).Finite := by
    letI := fq.fintype
    refine (Set.finite_range (fun p : Set.range q => F p.property.choose)).subset ?_
    rintro _ ⟨k,rfl⟩
    let p : Set.range q := ⟨_,k,rfl⟩
    exact ⟨p,β.ext (fun i => congrFun (show q p.property.choose = q k from p.property.choose_spec) i)⟩
  let S := ff.toFinset
  have mem (u) : u ∈ S ↔ ∃ k, F k = u := ff.mem_toFinset
  have act (k j : K) : A k (F j) = F (k*j) := by
    ext v x
    simp [F,A,R,mul_assoc,map_mul]
  let M : V →ₗ[E] (H → V) := ∑ u ∈ S, u
  have atx (v : V) (x : H) : M v x = ∑ u ∈ S, u v x := by
    simp [M,LinearMap.sum_apply,Finset.sum_apply]
  have my (v : V) : M v ∈ Y := by
    simp only [M,LinearMap.sum_apply]
    apply Y.sum_mem
    intro u hu
    obtain ⟨k,rfl⟩ := (mem u).mp hu
    exact stable k _ (s _).property
  have equiv (k : K) (v : V) (x : H) : M (τ k v) x = M v (x * k.val) := by
    rw [atx,atx]
    symm
    refine Finset.sum_bij (fun u _ => A k u) ?_ ?_ ?_ ?_
    · intro u hu; obtain ⟨j,rfl⟩ := (mem u).mp hu
      exact (mem _).mpr ⟨_,(act k j).symm⟩
    · intro u hu w hw h
      obtain ⟨i,rfl⟩ := (mem u).mp hu
      obtain ⟨j,rfl⟩ := (mem w).mp hw
      simpa only [act,inv_mul_cancel_left] using congrArg (A k⁻¹) h
    · intro u hu; obtain ⟨j,rfl⟩ := (mem u).mp hu
      exact ⟨F (k⁻¹*j),(mem _).mpr ⟨_,rfl⟩,by rw [act,mul_inv_cancel_left]⟩
    · intro u _
      have h : τ k⁻¹ (τ k v) = v := by rw [← mul_apply_eq_comp,← map_mul]; simp
      change u v _ = u (τ k⁻¹ (τ k v)) _
      rw [h]
  have mo (x : H) (hx : x ∉ K) (v : V) : M v x = 0 := by
    let T : Module.End E V := (LinearMap.proj x).comp M
    have h := out x hx T (by
      intro k l hkl
      ext w
      change M (τ k w) x = τ l (M w x)
      rw [equiv,hkl,cov _ (my w)])
    exact DFunLike.congr_fun h v
  have mn (v : V) : M v 1 = (S.card : E) • v := by
    rw [atx]
    calc
      _ = ∑ _u ∈ S, v := by
        apply Finset.sum_congr rfl
        intro u hu; obtain ⟨k,rfl⟩ := (mem u).mp hu
        change L (τ k⁻¹ v) (1 * k.val) = v
        rw [one_mul,← mul_one k.val,cov (L (τ k⁻¹ v)) (s _).property k,hL,← mul_apply_eq_comp,← map_mul]
        simp
      _ = _ := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hn : (S.card : E) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show S.Nonempty from ⟨F 1,(mem _).mpr ⟨_,rfl⟩⟩)).ne'
  intro v
  refine ⟨_,my ((S.card : E)⁻¹ • v),?_,fun x hx => mo x hx _⟩
  rw [mn,smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem Conjectures.LanglandsBridges.V3LevelMackeyPoincareRealization : (by
  classical
  exact
    ∀ (E H D V : Type) [Field E] [CharZero E] [Group H] [Group D]
      [AddCommGroup V] [Module E V] [FiniteDimensional E V]
      (K : Subgroup H) (B : Subgroup D) (Γ : Subgroup (H × D))
      (τ : Representation E K V) (e : V) (ℓ : V →ₗ[E] E) (b : D → E)
      (X : Submodule E (H → V)),
    let shift := fun (g : H) (f : H → V) (x : H) => f (x * g)
    let seed := fun x : H => if h : x ∈ K then τ ⟨x,h⟩ e else 0
    let kernel := fun (f : H → V) (y : H × D) (γ : Γ) =>
      ℓ (f (γ.val.1 * y.1)) * b (γ.val.2 * y.2)
    let period := fun (f : H → V) (y : H × D) => ∑ᶠ γ : Γ, kernel f y γ
    ℓ e = 1 → b 1 = 1 → (∀ d, b d ≠ 0 → d ∈ B) →
    (∀ γ : Γ, γ.val.1 ∈ K → γ.val.2 ∈ B → γ = 1) →
    (∀ g : H, ∃ S : Finset H, ∀ k : K, ∃ s ∈ S, g * k.val * s⁻¹ ∈ K) →
    (Set.range τ).Finite →
    (∀ v : V, v ≠ 0 → Submodule.span E (Set.range fun k : K => τ k v) = ⊤) →
    (∀ g : H, g ∉ K → ∀ T : Module.End E V,
      (∀ k l : K, g * k.val = l.val * g → T * τ k = τ l * T) → T = 0) →
    (∀ f, f ∈ X ↔ ((∀ k : K, ∀ x : H, f (k.val * x) = τ k (f x)) ∧
      ∃ S : Finset H, ∀ x, f x ≠ 0 → ∃ s ∈ S, x * s⁻¹ ∈ K)) →
    seed ∈ X ∧ period seed 1 = 1 ∧
    (∀ f ∈ X, ∀ y, (Function.support (kernel f y)).Finite) ∧
    (∀ f ∈ X, f ≠ 0 → Submodule.span E (Set.range fun g => shift g f) = X) ∧
    ∃ Φ : X →ₗ[E] (H × D → E), Function.Injective Φ ∧
      (∀ f : X, Φ f = period f.val) ∧
      (∀ f : X, ∀ γ : Γ, ∀ y, Φ f (γ.val * y) = Φ f y) ∧
      (∀ f : X, ∀ g : H, ∃ u : X, u.val = shift g f.val ∧
        ∀ y, Φ u y = Φ f (y * (g,1))) ∧
      LinearMap.range Φ = Submodule.span E (Set.range fun g : H =>
        fun y : H × D => period seed (y * (g,1)))) := by
  classical
  intro E H D V _ _ _ _ _ _ _ K B Γ τ e ℓ b X shift seed kernel period he hb hB hΓ hd ht hi ho hX
  have cov (f) (hf : f ∈ X) := ((hX f).mp hf).1
  have supp (f) (hf : f ∈ X) := ((hX f).mp hf).2
  have stable (g : H) (f) (hf : f ∈ X) : shift g f ∈ X := by
    apply (hX _).mpr
    constructor
    · intro k x; simp only [shift,mul_assoc,cov f hf]
    obtain ⟨S,hS⟩ := supp f hf
    refine ⟨S.image (fun s => s * g⁻¹),fun x hx => ?_⟩
    obtain ⟨s,hs,hm⟩ := hS (x*g) hx
    exact ⟨_,Finset.mem_image.mpr ⟨s,hs,rfl⟩,by simpa [mul_assoc] using hm⟩
  have gen (f) (hf : f ∈ X) (hn : f ≠ 0) :
      Submodule.span E (Set.range fun g => shift g f) = X := by
    let Y := Submodule.span E (Set.range fun g => shift g f)
    have le : Y ≤ X := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact stable g f hf)
    have base (g) : shift g f ∈ Y := Submodule.subset_span ⟨g,rfl⟩
    have st (g : H) (u) (hu : u ∈ Y) : shift g u ∈ Y := by
      let R : Module.End E (H → V) := { toFun := shift g, map_add' := by intros; rfl
                                        map_smul' := by intros; rfl }
      have h : Y ≤ Y.comap R := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a,rfl⟩
        change shift g (shift a f) ∈ Y
        simpa only [shift,mul_assoc] using base (g*a)
      exact h hu
    obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := by by_contra! h; exact hn (funext h)
    let ev : Y →ₗ[E] V := (LinearMap.proj 1).comp Y.subtype
    have sur (v : V) : ∃ u ∈ Y, u 1 = v := by
      have h : Submodule.span E (Set.range fun k : K => τ k (f a)) ≤ ev.range := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,rfl⟩
        refine ⟨⟨_,base (k.val*a)⟩,?_⟩
        change f (1 * (k.val*a)) = _
        rw [one_mul,cov f hf]
      rw [hi _ ha] at h
      obtain ⟨u,hu⟩ := h (show v ∈ (⊤ : Submodule E V) from trivial)
      exact ⟨_,u.property,hu⟩
    have lift := mpLift K τ Y (fun k => st k.val) (fun u hu => cov u (le hu))
      (fun u hu => mpOrbit K τ hd ht u (cov u (le hu)) (supp u (le hu))) ht sur ho
    refine le.antisymm ?_
    intro u hu
    obtain ⟨S,hS⟩ := supp u hu
    induction S using Finset.induction_on generalizing u with
    | empty =>
      have z : u = 0 := by
        ext x; by_contra h
        obtain ⟨s,hs,_⟩ := hS x h
        exact Finset.notMem_empty s hs
      rw [z]; exact Y.zero_mem
    | @insert s S _ ih =>
      obtain ⟨w,hw,hw1,hwo⟩ := lift (u s)
      have hw' := st s⁻¹ w hw
      have hsub := X.sub_mem hu (le hw')
      have hmem : u - shift s⁻¹ w ∈ Y := by
        apply ih hsub
        intro x hx
        change u x - w (x*s⁻¹) ≠ 0 at hx
        have nx : x*s⁻¹ ∉ K := by
          intro hm
          have h1 := cov u hu ⟨_,hm⟩ s
          have h2 := cov w (le hw) ⟨_,hm⟩ 1
          simp only [mul_one,inv_mul_cancel_right,hw1] at h1 h2
          exact hx (sub_eq_zero.mpr (h1.trans h2.symm))
        rw [hwo _ nx,sub_zero] at hx
        obtain ⟨t,ht',hm⟩ := hS x hx
        rcases Finset.mem_insert.mp ht' with rfl | ht''
        · exact (nx hm).elim
        exact ⟨t,ht'',hm⟩
      simpa using Y.add_mem hmem hw'
  have sk (k : K) : seed k.val = τ k e := by simp [seed,k.property]
  have so (x : H) (hx : x ∉ K) : seed x = 0 := by simp [seed,hx]
  have sx : seed ∈ X := by
    apply (hX _).mpr
    constructor
    · intro k x
      by_cases hx : x ∈ K
      · change seed (k * (⟨x,hx⟩ : K)).val = τ k (seed (⟨x,hx⟩ : K).val)
        rw [sk,sk,map_mul]; rfl
      have h : k.val*x ∉ K := fun hm => hx (by simpa using K.mul_mem (K.inv_mem k.property) hm)
      rw [so _ h,so _ hx,map_zero]
    · refine ⟨{1},fun x hx => ⟨1,by simp,?_⟩⟩
      simpa using (show x ∈ K from by by_contra h; exact hx (so x h))
  have s1 : seed 1 = e := by simpa using sk 1
  have nz (f) (y : H × D) (γ : Γ) (h : kernel f y γ ≠ 0) :
      f (γ.val.1*y.1) ≠ 0 ∧ γ.val.2*y.2 ∈ B := by
    unfold kernel at h
    exact ⟨fun z => h (by rw [z,map_zero,zero_mul]),hB _ (fun z => h (by rw [z,mul_zero]))⟩
  have p1 : period seed 1 = 1 := by
    have h (γ : Γ) (hne : γ ≠ 1) : kernel seed 1 γ = 0 := by
      by_contra hn
      obtain ⟨a,c⟩ := nz _ _ _ hn
      simp only [Prod.fst_one,Prod.snd_one,mul_one] at a c
      exact hne (hΓ γ (by by_contra h; exact a (so _ h)) c)
    unfold period
    rw [finsum_eq_single _ 1 h]
    simp [kernel,s1,he,hb]
  have fin (f) (hf : f ∈ X) (y) : (Function.support (kernel f y)).Finite := by
    obtain ⟨S,hS⟩ := supp f hf
    let P (s : H) := {γ : Γ | γ.val.1*y.1*s⁻¹ ∈ K ∧ γ.val.2*y.2 ∈ B}
    have small (s) : (P s).Subsingleton := by
      intro γ hγ δ hδ
      apply mul_inv_eq_one.mp
      apply hΓ
      · change γ.val.1 * δ.val.1⁻¹ ∈ K
        have h := K.mul_mem hγ.1 (K.inv_mem hδ.1)
        rw [show γ.val.1*y.1*s⁻¹ * (δ.val.1*y.1*s⁻¹)⁻¹ = γ.val.1 * δ.val.1⁻¹ by group] at h
        exact h
      · change γ.val.2 * δ.val.2⁻¹ ∈ B
        have h := B.mul_mem hγ.2 (B.inv_mem hδ.2)
        rw [show γ.val.2*y.2 * (δ.val.2*y.2)⁻¹ = γ.val.2 * δ.val.2⁻¹ by group] at h
        exact h
    refine (S.finite_toSet.biUnion (fun s _ => (small s).finite)).subset ?_
    intro γ hγ
    obtain ⟨a,c⟩ := nz f y γ hγ
    obtain ⟨s,hs,hm⟩ := hS _ a
    exact Set.mem_iUnion₂.mpr ⟨s,hs,hm,c⟩
  have right (f) (g : H) (y : H × D) : period (shift g f) y = period f (y * (g,1)) := by
    simp [period,kernel,shift,mul_assoc]
  let Φ : X →ₗ[E] (H × D → E) :=
    { toFun := fun f => period f.val
      map_add' := by
        intro f u; funext y
        change ∑ᶠ γ, kernel (f.val + u.val) y γ = period f.val y + period u.val y
        unfold period
        rw [← finsum_add_distrib (fin _ f.property y) (fin _ u.property y)]
        simp [kernel,add_mul]
      map_smul' := by
        intro c f; funext y
        change ∑ᶠ γ, kernel (c • f.val) y γ = c * period f.val y
        unfold period
        rw [mul_finsum]
        simp [kernel,mul_assoc] }
  have propagate (Z : Submodule E (H × D → E)) (f : X) (hn : f.val ≠ 0)
      (h : ∀ g : H, (fun y => period f.val (y * (g,1))) ∈ Z) (u : X) : Φ u ∈ Z := by
    have sub : Submodule.span E (Set.range fun g => shift g f.val) ≤ (Z.comap Φ).map X.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      refine ⟨⟨_,stable g _ f.property⟩,?_,rfl⟩
      change period (shift g f.val) ∈ Z
      rw [show period (shift g f.val) = _ from funext (right f.val g)]
      exact h g
    rw [gen _ f.property hn] at sub
    obtain ⟨w,hw,heq⟩ := sub u.property
    have : w = u := Subtype.ext heq
    subst w; exact hw
  refine ⟨sx,p1,fin,gen,Φ,?_,fun _ => rfl,?_,fun f g => ⟨⟨_,stable g _ f.property⟩,rfl,right _ _⟩,?_⟩
  · intro f u h
    apply sub_eq_zero.mp
    apply Subtype.ext
    by_contra hn
    have z : period (f-u).val = 0 := show Φ (f-u) = 0 by rw [map_sub,h,sub_self]
    let atOne : (H × D → E) →ₗ[E] E := LinearMap.proj 1
    have hz : period seed 1 = 0 := propagate atOne.ker (f-u) hn
      (fun g => show period (f-u).val (1 * (g,1)) = 0 from congrFun z _) ⟨seed,sx⟩
    exact one_ne_zero (p1.symm.trans hz)
  · intro f γ y
    change period f.val _ = period f.val _
    unfold period
    have eq (δ : Γ) : kernel f.val (γ.val*y) δ = kernel f.val y (δ*γ) := by
      simp [kernel,mul_assoc]
    have a := fin _ f.property (γ.val*y)
    have c := fin _ f.property y
    rw [finsum_eq_sum_of_support_subset _ a.coe_toFinset.ge,
        finsum_eq_sum_of_support_subset _ c.coe_toFinset.ge]
    refine Finset.sum_bij (fun δ _ => δ*γ) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_ (fun δ _ => eq δ)
    · intro δ hδ
      rw [c.mem_toFinset]
      rw [a.mem_toFinset] at hδ
      exact show kernel f.val y (δ*γ) ≠ 0 from (eq δ) ▸ (show kernel f.val (γ.val*y) δ ≠ 0 from hδ)
    · intro δ hδ
      refine ⟨δ*γ⁻¹,?_,inv_mul_cancel_right _ _⟩
      rw [a.mem_toFinset]
      change kernel f.val (γ.val*y) (δ*γ⁻¹) ≠ 0
      rw [eq,inv_mul_cancel_right]
      exact c.mem_toFinset.mp hδ
  · apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      refine propagate _ ⟨seed,sx⟩ ?_ ?_ u
      · change seed ≠ 0
        intro h
        have ez : e = 0 := s1.symm.trans (congrFun h 1)
        simp [ez] at he
      · intro g; exact Submodule.subset_span ⟨g,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact ⟨⟨_,stable g _ sx⟩,funext (right seed g)⟩
