import Mathlib

private theorem finiteExpr {A V : Type} [AddCommGroup V] [Module ℂ V]
    (v : A → V) (z : V) (hz : z ∈ Submodule.span ℂ (Set.range v)) :
    ∃ n : ℕ, ∃ b : Fin n → A, ∃ c : Fin n → ℂ, (∑ i, c i • v (b i)) = z := by
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,rfl⟩ := hu
    exact ⟨1, fun _ => a, fun _ => 1, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | add u w _ _ hu hw =>
    obtain ⟨n,b,c,rfl⟩ := hu
    obtain ⟨m,d,e,rfl⟩ := hw
    exact ⟨n+m, Fin.append b d, Fin.append c e, by simp [Fin.sum_univ_add]⟩
  | smul r u _ hu =>
    obtain ⟨n,b,c,rfl⟩ := hu
    exact ⟨n,b,fun i => r * c i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem prescribed {G V X : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G V) (π : Representation ℂ G X)
    (v : V) (x : X) (hv : Submodule.span ℂ (Set.range fun a => ρ a v) = ⊤)
    (hx : Submodule.span ℂ (Set.range fun a => π a x) = ⊤)
    (rel : ∀ (n : ℕ) (b : Fin n → G) (c : Fin n → ℂ),
      (∑ i, c i • ρ (b i) v) = 0 → (∑ i, c i • π (b i) x) = 0) :
    ∃ p : V →ₗ[ℂ] X, p v = x ∧ Function.Surjective p ∧ ∀ a u, p (ρ a u) = π a (p u) := by
  let d := fun a => (ρ a v, π a x)
  let S := Submodule.span ℂ (Set.range d)
  have ex : ∀ u : V, ∃ t : X, (u,t) ∈ S := by
    intro u
    have hu : u ∈ Submodule.span ℂ (Set.range fun a => ρ a v) := hv.symm ▸ (Submodule.mem_top : u ∈ (⊤ : Submodule ℂ V))
    induction hu using Submodule.span_induction with
    | mem _ h => obtain ⟨a,rfl⟩ := h; exact ⟨π a x, Submodule.subset_span ⟨a,rfl⟩⟩
    | zero => exact ⟨0,S.zero_mem⟩
    | add _ _ _ _ h k => obtain ⟨t,ht⟩ := h; obtain ⟨s,hs⟩ := k; exact ⟨t+s,S.add_mem ht hs⟩
    | smul r _ _ h => obtain ⟨t,ht⟩ := h; exact ⟨r • t,S.smul_mem r ht⟩
  choose f hf using ex
  have uniq (u : V) (t : X) (ht : (u,t) ∈ S) : f u = t := by
    obtain ⟨n,b,c,H⟩ := finiteExpr d _ (S.sub_mem (hf u) ht)
    have h1 := congrArg (LinearMap.fst ℂ V X) H
    have h2 := congrArg (LinearMap.snd ℂ V X) H
    simp [map_sum,d] at h1 h2
    exact sub_eq_zero.mp (h2.symm.trans (rel n b c h1))
  let p : V →ₗ[ℂ] X := {
    toFun := f
    map_add' := fun u w => uniq _ _ (S.add_mem (hf u) (hf w))
    map_smul' := fun r u => uniq _ _ (S.smul_mem r (hf u)) }
  have gen (a : G) : p (ρ a v) = π a x := uniq _ _ (Submodule.subset_span ⟨a,rfl⟩)
  refine ⟨p, by simpa using gen 1, ?_, ?_⟩
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hx]
    exact Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact ⟨_,gen a⟩)
  · intro a u
    have hu : u ∈ Submodule.span ℂ (Set.range fun b => ρ b v) := by rw [hv]; trivial
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b,rfl⟩ := h
      rw [gen, ← mul_apply_eq_comp, ← map_mul, gen, map_mul, mul_apply_eq_comp]
    | zero => simp
    | add _ _ _ _ h k => simp only [map_add,h,k]
    | smul _ _ _ h => simp only [map_smul,h]

private def rightRep {G : Type} [Group G] (S : Submodule ℂ (G → ℂ))
    (hs : ∀ a : G, ∀ f ∈ S, (fun g => f (g*a)) ∈ S) : Representation ℂ G S where
  toFun a := {
    toFun := fun f => ⟨_,hs a f f.property⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext g
    exact congrArg f.val (mul_one g)
  map_mul' a b := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext g
    exact congrArg f.val (mul_assoc g a b).symm

open Filter Topology

private theorem compactLift {G V X : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ G V) (π : Representation ℂ G X) (p : V →ₗ[ℂ] X)
    (sur : Function.Surjective p) (eqv : ∀ a u, p (ρ a u) = π a (p u))
    (sm : ∀ u, IsLocallyConstant (fun a => ρ a u)) (J : Subgroup G)
    (hc : IsCompact (J : Set G)) (w : X) (hw : ∀ j ∈ J, π j w = w) :
    ∃ u, p u = w ∧ ∀ j ∈ J, ρ j u = u := by
  classical
  obtain ⟨v,rfl⟩ := sur w
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hc
  let f := fun j : J => ρ j.val v
  have lf : IsLocallyConstant f := fun s => (sm v s).preimage continuous_subtype_val
  have fin : (Set.range f).Finite := by
    let U := fun z : V => f ⁻¹' ({z} : Set V)
    have cov : (Set.univ : Set J) ⊆ ⋃ z : V, U z := by
      intro j _
      exact Set.mem_iUnion.mpr ⟨f j,rfl⟩
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun z => lf {z}) cov
    apply s.finite_toSet.subset
    rintro _ ⟨j,rfl⟩
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ j))
    obtain ⟨hzs,he⟩ := Set.mem_iUnion.mp hz
    change f j = z at he
    exact he.symm ▸ hzs
  let O := fin.toFinset
  have mem (z : V) : z ∈ O ↔ ∃ j : J, f j = z := Set.Finite.mem_toFinset _
  have ne : O.Nonempty := ⟨_, (mem _).mpr ⟨1,rfl⟩⟩
  have nz : (O.card : ℂ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  refine ⟨(O.card : ℂ)⁻¹ • ∑ z ∈ O, z, ?_, ?_⟩
  · have sum : (∑ z ∈ O, p z) = ∑ _z ∈ O, p v := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨j,rfl⟩ := (mem z).mp hz
      exact (eqv j.val v).trans (hw _ j.property)
    rw [map_smul,map_sum,sum,Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ nz]
  · intro j hj
    rw [map_smul,map_sum]
    apply congrArg (fun t : V => (O.card : ℂ)⁻¹ • t)
    have act (a : G) (ha : a ∈ J) (z : V) (hz : z ∈ O) : ρ a z ∈ O := by
      obtain ⟨k,rfl⟩ := (mem _).mp hz
      exact (mem _).mpr ⟨⟨a*k.val,J.mul_mem ha k.property⟩,by simp [f,map_mul]⟩
    have undo (a : G) (z : V) : ρ a⁻¹ (ρ a z) = z := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    apply Finset.sum_bij (fun z _ => ρ j z) (act j hj)
    · intro z _ t _ he
      simpa only [undo] using congrArg (ρ j⁻¹) he
    · intro z hz
      exact ⟨_,act _ (J.inv_mem hj) z hz,by simpa only [inv_inv] using undo j⁻¹ z⟩
    · intros; rfl

private theorem heightZero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P J : Subgroup G) (hp : IsClosed (P : Set G)) (hj : IsCompact (J : Set G))
    (H : P → ℂ) (hc : Continuous H) (ha : ∀ a b, H (a*b) = H a + H b)
    (c : G) (b : P) (hb : c⁻¹ * b.val * c ∈ J) : H b = 0 := by
  let S : Set P := Subtype.val ⁻¹' ((fun j : G => c*j*c⁻¹) '' (J : Set G))
  have hs : IsCompact S := hp.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hj.image (by fun_prop : Continuous (fun j : G => c*j*c⁻¹)))
  have mem (d : P) : d ∈ S ↔ c⁻¹*d.val*c ∈ J := by
    constructor
    · rintro ⟨j,hj',e⟩
      rw [← e]; simpa [mul_assoc] using hj'
    · intro hd; exact ⟨_,hd,by simp [mul_assoc]⟩
  obtain ⟨d,hd,hm⟩ := hs.exists_isMaxOn ⟨b,(mem b).mpr hb⟩ hc.norm.continuousOn
  have dd : d*d ∈ S := by
    apply (mem _).mpr
    simpa [mul_assoc] using J.mul_mem ((mem d).mp hd) ((mem d).mp hd)
  have h1 : ‖H (d*d)‖ ≤ ‖H d‖ := hm dd
  rw [ha, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h1
  have h2 : ‖H b‖ ≤ ‖H d‖ := hm ((mem b).mpr hb)
  exact norm_le_zero_iff.mp (by linarith)

private theorem spanSmooth {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (s : Set V)
    (top : Submodule.span ℂ s = ⊤)
    (gen : ∀ u ∈ s, ∀ a : G, ∀ᶠ b in 𝓝 a, ρ b u = ρ a u) :
    ∀ u, IsLocallyConstant (fun a => ρ a u) := by
  intro u
  have hu : u ∈ Submodule.span ℂ s := by rw [top]; trivial
  suffices ∀ a : G, ∀ᶠ b in 𝓝 a, ρ b u = ρ a u by
    intro t
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    filter_upwards [this a] with b hb
    change ρ b u ∈ t
    rwa [hb]
  induction hu using Submodule.span_induction with
  | mem u h => exact gen u h
  | zero => intro a; simp
  | add u v _ _ h k =>
    intro a; filter_upwards [h a,k a] with b hb kb; rw [map_add,map_add,hb,kb]
  | smul r u _ h => intro a; filter_upwards [h a] with b hb; rw [map_smul,map_smul,hb]

private theorem subtypeSpan {A V : Type} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (v : A → S) (hs : Submodule.span ℂ (Set.range fun a => (v a).val) = S) :
    Submodule.span ℂ (Set.range v) = ⊤ := by
  let U := Submodule.span ℂ (Set.range v)
  have le : S ≤ U.map S.subtype := by
    conv => lhs; rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨v a,Submodule.subset_span ⟨a,rfl⟩,rfl⟩
  apply top_unique
  intro z _
  obtain ⟨u,hu,he⟩ := le z.property
  exact (Subtype.ext he : u = z) ▸ hu

theorem Conjectures.LanglandsBridges.V3SourceNormalizedSlicePrescribedQuotient : (by
  classical
  exact
    ∀ (G M X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [AddCommGroup X] [Module ℂ X] (P K : Subgroup G) (ι : M →* G) (q : P →* M)
      (h : M → ℂ) (ψ : G → ℂ) (π : Representation ℂ G X) (x : X),
    let rg := fun (a : G) (f : G → ℂ) (g : G) => f (g*a)
    let rm := fun (b : M) (u : M → ℂ) (m : M) => u (m*b)
    let cut := fun (f : G → ℂ) (g : G) (m : M) => f (ι m * g)
    let twist := fun (u : M → ℂ) (m : M) => Complex.exp (-(h m)) * u m
    let stable := fun (T : Submodule ℂ (M → ℂ)) => ∀ b u, u ∈ T → rm b u ∈ T
    let T := Submodule.span ℂ (Set.range (cut ψ))
    let C := Submodule.span ℂ (Set.range (fun g => twist (cut ψ g)))
    let Y := Submodule.span ℂ (Set.range (fun a => rg a ψ))
    IsClosed (P : Set G) → Continuous ι → Continuous q →
    (∀ m, ∃ b : P, b.val = ι m ∧ q b = m) →
    Continuous h → IsLocallyConstant h → (∀ b c, h (b*c) = h b + h c) →
    IsOpen (K : Set G) → (∀ a ∈ K, rg a ψ = ψ) →
    (∀ b : P, ∀ g, cut ψ (b.val * g) = rm (q b) (cut ψ g)) →
    T ≠ ⊥ → stable T →
    (∀ U : Submodule ℂ (M → ℂ), U ≤ T → stable U → U = ⊥ ∨ U = T) →
    x ≠ 0 → (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range fun a => π a y) = ⊤) →
    (∀ (n : ℕ) (b : Fin n → G) (c : Fin n → ℂ),
       (∀ g, ∑ i, c i * ψ (g * b i) = 0) → ∑ i, c i • π (b i) x = 0) →
    ∃ (τ : Representation ℂ G Y) (σ : Representation ℂ M C)
      (ev : Y →ₗ[ℂ] (G → C)) (p : Y →ₗ[ℂ] X) (y : Y),
      y.val = ψ ∧ p y = x ∧ Function.Surjective p ∧ Function.Injective ev ∧
      (∀ a f, (τ a f).val = rg a f.val ∧ p (τ a f) = π a (p f)) ∧
      (∀ m u, (σ m u).val = rm m u.val) ∧
      (∀ f : Y, IsLocallyConstant (fun a => τ a f)) ∧
      (∀ u : C, IsLocallyConstant (fun b => σ b u)) ∧
      (∀ u : C, u ≠ 0 → Submodule.span ℂ (Set.range fun b => σ b u) = ⊤) ∧
      (∀ f g, (ev f g).val = twist (cut f.val g)) ∧
      (∀ b : P, ∀ f g, ev f (b.val * g) = Complex.exp (h (q b)) • σ (q b) (ev f g)) ∧
      (∀ f a g, ev (τ a f) g = ev f (g*a)) ∧
      ∀ J : Subgroup G, IsCompact (J : Set G) →
      ∀ w : X, w ≠ 0 → (∀ j ∈ J, π j w = w) →
      ∃ f : Y, p f = w ∧ (∀ j ∈ J, τ j f = f) ∧
        ∀ D : Set G, (∀ g, ∃ b : P, ∃ c ∈ D, ∃ j ∈ J, g = b.val * c * j) →
        ∃ c ∈ D, ev f c ≠ 0 ∧
          ∀ b : P, c⁻¹ * b.val * c ∈ J → σ (q b) (ev f c) = ev f c) := by
  classical
  intro G M X _ _ _ _ _ _ _ _ P K ι q h ψ π x rg rm cut twist stable T C Y
    hP hi hq sectionQ hh hl hadd hK fixK cov _ st simple hx irr rel
  have ys : ∀ a : G, ∀ f ∈ Y, rg a f ∈ Y := by
    intro a f hf
    induction hf using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨b,rfl⟩ := e
      exact Submodule.subset_span ⟨a*b,by funext g; simp [rg,mul_assoc]⟩
    | zero => exact Y.zero_mem
    | add _ _ _ _ h₁ h₂ => exact Y.add_mem h₁ h₂
    | smul r _ _ h₁ => exact Y.smul_mem r h₁
  let τ := rightRep Y ys
  let y : Y := ⟨ψ, Submodule.subset_span ⟨1,by funext g; simp [rg]⟩⟩
  have ytop : Submodule.span ℂ (Set.range fun a => τ a y) = ⊤ :=
    subtypeSpan Y (fun a => τ a y) rfl
  obtain ⟨p,py,sur,peq⟩ := prescribed τ π y x ytop (irr x hx) (by
    intro n b c e
    apply rel n b c
    intro g
    have t := congrArg Y.subtype e
    rw [map_sum,map_zero] at t
    have u := congrFun t g
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,Pi.zero_apply] at u
    exact u)
  have yl (a : G) : ∀ᶠ b in 𝓝 a, τ b y = τ a y := by
    have hc : Continuous (fun b : G => a⁻¹*b) := by fun_prop
    filter_upwards [(hK.preimage hc).mem_nhds (show a ∈ (fun b => a⁻¹*b) ⁻¹' (K : Set G) by simp)] with b hb
    apply Subtype.ext; funext g
    change ψ (g*b) = ψ (g*a)
    simpa [rg,mul_assoc] using congrFun (fixK (a⁻¹*b) hb) (g*a)
  have smY : ∀ f, IsLocallyConstant (fun a => τ a f) := by
    apply spanSmooth τ _ ytop
    rintro _ ⟨g,rfl⟩ a
    filter_upwards [(show Continuous (fun b : G => b*g) by fun_prop).continuousAt.eventually (yl (a*g))] with b hb
    change τ (b*g) y = τ (a*g) y at hb
    simpa only [map_mul,mul_apply_eq_comp] using hb
  let L : (M → ℂ) →ₗ[ℂ] (M → ℂ) := {
    toFun := twist
    map_add' := by intros; funext m; simp [twist,mul_add]
    map_smul' := by intros; funext m; simp [twist,mul_left_comm] }
  have CL : C = T.map L := by
    unfold T C
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have tr (b : M) (u : M → ℂ) : rm b (L u) = Complex.exp (-h b) • L (rm b u) := by
    funext m
    change Complex.exp (-h (m*b)) * u (m*b) = Complex.exp (-h b) * (Complex.exp (-h m) * u (m*b))
    rw [hadd,neg_add_rev,Complex.exp_add,mul_assoc]
  have cs : stable C := by
    intro b u hu
    rw [CL] at hu ⊢
    obtain ⟨v,hv,rfl⟩ := hu
    rw [tr]
    exact Submodule.smul_mem _ _ ⟨_,st b v hv,rfl⟩
  let σ := rightRep C cs
  have sirr : ∀ u : C, u ≠ 0 → Submodule.span ℂ (Set.range fun b => σ b u) = ⊤ := by
    intro u hu
    let W := Submodule.span ℂ (Set.range fun b => σ b u)
    let B := W.map C.subtype
    have bs : stable B := by
      rintro b _ ⟨v,hv,rfl⟩
      refine ⟨σ b v,?_,rfl⟩
      induction hv using Submodule.span_induction with
      | mem _ e => obtain ⟨a,rfl⟩ := e; exact Submodule.subset_span ⟨b*a,by simp [map_mul]⟩
      | zero => rw [map_zero]; exact W.zero_mem
      | add _ _ _ _ h₁ h₂ => rw [map_add]; exact W.add_mem h₁ h₂
      | smul r _ _ h₁ => rw [map_smul]; exact W.smul_mem r h₁
    let U := T ⊓ B.comap L
    have us : stable U := by
      intro b v hv
      refine ⟨st b v hv.1,?_⟩
      have t := bs b (L v) hv.2
      rw [tr] at t
      change L (rm b v) ∈ B
      simpa only [inv_smul_smul₀ (Complex.exp_ne_zero _)] using B.smul_mem (Complex.exp (-h b))⁻¹ t
    have all : U = T := by
      rcases simple U inf_le_left us with e|e
      · have hval : u.val ∈ T.map L := (show C ≤ T.map L from CL.le) u.property
        obtain ⟨v,hv,he⟩ := hval
        have vu : v ∈ U := ⟨hv,show L v ∈ B from ⟨u,Submodule.subset_span ⟨1,by simp⟩,he.symm⟩⟩
        rw [e,Submodule.mem_bot] at vu
        exact (hu (Subtype.ext (he.symm.trans (by rw [vu,map_zero]; rfl)))).elim
      · exact e
    apply top_unique
    intro z _
    have hz : z.val ∈ T.map L := (show C ≤ T.map L from CL.le) z.property
    obtain ⟨v,hv,he⟩ := hz
    have hU : v ∈ U := all.symm ▸ hv
    obtain ⟨t,ht,et⟩ := (show L v ∈ B from hU.2)
    exact (Subtype.ext (et.trans he) : t = z) ▸ ht
  have slices (f : G → ℂ) (hf : f ∈ Y) (g : G) : cut f g ∈ T ∧
      ∀ b : P, cut f (b.val*g) = rm (q b) (cut f g) := by
    induction hf using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨a,rfl⟩ := e
      have eq (z : G) : cut (rg a ψ) z = cut ψ (z*a) := by funext m; simp [cut,rg,mul_assoc]
      rw [eq]
      exact ⟨Submodule.subset_span ⟨_,rfl⟩,fun b => by rw [eq,mul_assoc,cov]⟩
    | zero => exact ⟨T.zero_mem,fun _ => rfl⟩
    | add _ _ _ _ h₁ h₂ => exact ⟨T.add_mem h₁.1 h₂.1, fun b => congrArg₂ (· + ·) (h₁.2 b) (h₂.2 b)⟩
    | smul r _ _ h₁ => exact ⟨T.smul_mem r h₁.1,fun b => congrArg (r • ·) (h₁.2 b)⟩
  let ev : Y →ₗ[ℂ] (G → C) := {
    toFun := fun f g => ⟨L (cut f.val g), by rw [CL]; exact ⟨_,(slices _ f.property g).1,rfl⟩⟩
    map_add' := by intro f z; funext g; apply Subtype.ext; exact map_add L (cut f.val g) (cut z.val g)
    map_smul' := by intro r f; funext g; apply Subtype.ext; exact map_smul L r (cut f.val g) }
  have inj : Function.Injective ev := by
    intro f z e
    apply Subtype.ext; funext g
    have he := congrFun (congrArg Subtype.val (congrFun e g)) 1
    change Complex.exp (-h 1) * f.val (ι 1*g) = Complex.exp (-h 1) * z.val (ι 1*g) at he
    simpa using mul_left_cancel₀ (Complex.exp_ne_zero _) he
  have equiv (b : P) (f : Y) (g : G) : ev f (b.val*g) = Complex.exp (h (q b)) • σ (q b) (ev f g) := by
    apply Subtype.ext
    change L (cut f.val (b.val*g)) = Complex.exp (h (q b)) • rm (q b) (L (cut f.val g))
    rw [(slices _ f.property g).2 b,tr,smul_smul,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_smul]
  have right (f : Y) (a g : G) : ev (τ a f) g = ev f (g*a) := by
    apply Subtype.ext; apply congrArg L; funext m
    exact congrArg f.val (mul_assoc (ι m) g a)
  have smC : ∀ u : C, IsLocallyConstant (fun b => σ b u) := by
    apply spanSmooth σ _ (subtypeSpan C (ev y) rfl)
    rintro _ ⟨g,rfl⟩ a
    have form (m : M) : σ m (ev y g) = Complex.exp (-h m) • ev (τ (ι m*g) y) 1 := by
      obtain ⟨b,hb,hqb⟩ := sectionQ m
      rw [right,one_mul,← hb,equiv,hqb,smul_smul,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_smul]
    have hc : Continuous (fun m => ι m*g) := hi.mul continuous_const
    filter_upwards [hc.continuousAt.eventually (yl (ι a*g)), (hl {h a}).mem_nhds (show a ∈ h ⁻¹' {h a} from rfl)] with b eb eh
    change h b = h a at eh
    change τ (ι b*g) y = τ (ι a*g) y at eb
    rw [form,form,eh,eb]
  refine ⟨τ,σ,ev,p,y,rfl,py,sur,inj,fun a f => ⟨rfl,peq a f⟩,fun _ _ => rfl,smY,smC,sirr,
    fun _ _ => rfl,equiv,right,?_⟩
  intro J hj w hw fixw
  obtain ⟨f,pf,fixf⟩ := compactLift τ π p sur peq smY J hj w fixw
  refine ⟨f,pf,fixf,?_⟩
  intro D cover
  have ex : ∃ g, ev f g ≠ 0 := by
    by_contra! hn
    have ef : ev f = ev 0 := by rw [map_zero]; exact funext hn
    exact hw (pf.symm.trans (by rw [inj ef,map_zero]))
  obtain ⟨g,hg⟩ := ex
  obtain ⟨b,c,hc,j,hj',rfl⟩ := cover g
  rw [← right,fixf j hj',equiv] at hg
  refine ⟨c,hc,fun e => hg (by rw [e,map_zero,smul_zero]),?_⟩
  intro d hd
  have h0 := heightZero P J hP hj (fun z => h (q z)) (hh.comp hq)
    (fun a b => by rw [map_mul,hadd]) c d hd
  change h (q d) = 0 at h0
  have e := equiv d f c
  rw [h0,Complex.exp_zero,one_smul] at e
  rw [← e,show d.val*c = c*(c⁻¹*d.val*c) by group,← right,fixf _ hd]
