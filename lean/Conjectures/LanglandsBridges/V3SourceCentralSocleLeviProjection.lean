import Mathlib

namespace SourceProjection

variable {G M X : Type} [Group G] [Group M] [AddCommGroup X] [Module ℂ X]

def sh (b : M) (u : M → ℂ) := fun m => u (m*b)
def stable (V : Submodule ℂ (M → ℂ)) := ∀ b u, u ∈ V → sh b u ∈ V
def simple (T : Submodule ℂ (M → ℂ)) := T ≠ ⊥ ∧ stable T ∧
    ∀ U : Submodule ℂ (M → ℂ), U ≤ T → stable U → U = ⊥ ∨ U = T
def ct (ι : M →* G) (f : G → ℂ) (g : G) := fun m => f (ι m * g)
def carries (π : Representation ℂ G X) (x : X) (f : G → ℂ) := ∀ (n : ℕ) (b : Fin n → G) (a : Fin n → ℂ),
    (∀ g, ∑ i, a i * f (g * b i) = 0) → ∑ i, a i • π (b i) x = 0
def zsh (ι : M →* G) (z : ↥(Subgroup.center M)) (f : G → ℂ) := fun g => f (ι z.val * g)
def zorb (ι : M →* G) (f : G → ℂ) := Submodule.span ℂ (Set.range (fun z => zsh ι z f))
def big (ι : M →* G) (φ : G → ℂ) := Submodule.span ℂ {f : G → ℂ | ∃ (z : ↥(Subgroup.center M)) (a : G), ∀ g, f g = φ (ι z.val * g * a)}
def proj (V : Submodule ℂ (M → ℂ)) (p : Module.End ℂ (M → ℂ)) :=
  ∃ T, T ≤ V ∧ simple T ∧ (∀ u ∈ T, p u = u) ∧
    (∀ u ∈ V, p u ∈ T ∧ ∀ b, p (sh b u) = sh b (p u))

def MinTest (U : Submodule ℂ (M → ℂ)) : Prop :=
  ∀ (S : Set (Submodule ℂ (M → ℂ))), S.Nonempty → (∀ A ∈ S, stable A) →
    ∃ A ∈ S, ∀ B ∈ S, B ≤ A → ∀ u ∈ U, u ∈ A → u ∈ B

lemma addSimple {U T : Submodule ℂ (M → ℂ)} (hs : stable U) (hU : MinTest U)
    (ht : simple T) : stable (U ⊔ T) ∧ MinTest (U ⊔ T) := by
  constructor
  · intro b u hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    exact Submodule.mem_sup.mpr ⟨_,hs b _ hv,_,ht.2.1 b _ hw,rfl⟩
  intro S hS H
  obtain ⟨A,hA,h⟩ := hU S hS H
  by_cases e : ∀ B ∈ S, B ≤ A → ∀ u ∈ U ⊔ T, u ∈ A → u ∈ B
  · exact ⟨A,hA,e⟩
  push Not at e
  obtain ⟨B,hB,hBA,w,hw,hwA,hwB⟩ := e
  have hi : T ⊓ (B ⊔ U) = ⊥ := by
    have st : stable (T ⊓ (B ⊔ U)) := by
      rintro b u ⟨hu,hv⟩
      refine ⟨ht.2.1 b _ hu, ?_⟩
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
      exact Submodule.mem_sup.mpr ⟨_,H B hB b _ hy,_,hs b _ hz,rfl⟩
    rcases ht.2.2 _ inf_le_left st with hb | hall
    · exact hb
    exfalso
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hw
    have hx : v ∈ T ⊓ (B ⊔ U) := by rw [hall]; exact hv
    obtain ⟨b,hb,z,hz,he'⟩ := Submodule.mem_sup.mp hx.2
    have heq : w - b = u + z := by rw [← he,← he']; abel
    have hd := h B hB hBA (w-b) (heq.symm ▸ U.add_mem hu hz) (A.sub_mem hwA (hBA hb))
    exact hwB ((sub_add_cancel w b) ▸ B.add_mem hd hb)
  refine ⟨B,hB,?_⟩
  intro C hC hCB f hf hfB
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hf
  have hv0 : v ∈ T ⊓ (B ⊔ U) :=
    ⟨hv,Submodule.mem_sup.mpr ⟨f,hfB,-u,U.neg_mem hu, by rw [← he]; abel⟩⟩
  rw [hi,Submodule.mem_bot] at hv0
  rw [hv0,add_zero] at he
  exact h C hC (hCB.trans hBA) f (he ▸ hu) (hBA hfB)

lemma coverReps (V : Submodule ℂ (M → ℂ))
    (he : V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧ simple T ∧ u ∈ T})
    (S : Finset (M → ℂ)) (hS : ∀ f ∈ S, f ∈ V) :
    ∃ U : Submodule ℂ (M → ℂ), stable U ∧ MinTest U ∧ ∀ f ∈ S, f ∈ U := by
  classical
  have addOne (f : M → ℂ) (hf : f ∈ V) :
      ∀ U, stable U → MinTest U → ∃ W, stable W ∧ MinTest W ∧ U ≤ W ∧ f ∈ W := by
    rw [he] at hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨T,_,hs,hf⟩ := h
      intro U hu hm
      exact ⟨U ⊔ T, (addSimple hu hm hs).1, (addSimple hu hm hs).2,
        le_sup_left, Submodule.mem_sup_right hf⟩
    | zero => exact fun U hu hm => ⟨U,hu,hm,le_rfl,U.zero_mem⟩
    | add f g _ _ ih jh =>
      intro U hu hm
      obtain ⟨W,hw,mw,uw,fw⟩ := ih U hu hm
      obtain ⟨V',hv,mv,wv,gv⟩ := jh W hw mw
      exact ⟨V',hv,mv,uw.trans wv,V'.add_mem (wv fw) gv⟩
    | smul a f _ ih =>
      intro U hu hm
      obtain ⟨W,hw,mw,uw,fw⟩ := ih U hu hm
      exact ⟨W,hw,mw,uw,W.smul_mem _ fw⟩
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊥,?_,?_, by simp⟩
    · intro b u hu
      rw [Submodule.mem_bot] at hu
      subst u
      rw [Submodule.mem_bot]; rfl
    · rintro R ⟨A,hA⟩ _
      refine ⟨A,hA,?_⟩
      intro B _ _ u hu _
      rw [Submodule.mem_bot] at hu
      rw [hu]
      exact B.zero_mem
  | @insert x S _ ih =>
    obtain ⟨U,hU,hm,hSU⟩ := ih fun y hy => hS y (Finset.mem_insert_of_mem hy)
    obtain ⟨W,hw,mw,uw,xw⟩ := addOne x (hS x (Finset.mem_insert_self _ _)) U hU hm
    refine ⟨W,hw,mw,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact xw
    · exact uw (hSU _ h)

def sl (ι : M →* G) (f : G → ℂ) := Submodule.span ℂ (Set.range (ct ι f))
noncomputable def project (ι : M →* G) (p : Module.End ℂ (M → ℂ)) (ζ : G → ℂ) :=
  fun g => p (ct ι ζ g) 1
lemma ct_mem (ι : M →* G) (f : G → ℂ) (g : G) : ct ι f g ∈ sl ι f :=
  Submodule.subset_span ⟨g,rfl⟩
lemma sl_stable (ι : M →* G) (f : G → ℂ) : stable (sl ι f) := by
  intro b u hu
  unfold sl at hu
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨g,rfl⟩ := h
    have e : sh b (ct ι f g) = ct ι f (ι b * g) := by
      funext m
      simp [sh,ct,mul_assoc]
    rw [e]
    exact ct_mem _ _ _
  | zero => exact (sl ι f).zero_mem
  | add _ _ _ _ hx hy => exact (sl ι f).add_mem hx hy
  | smul a _ _ hx => exact (sl ι f).smul_mem a hx
lemma sl_scalar (ι : M →* G) (ζ : G → ℂ) (χ : ↥(Subgroup.center M) →* ℂˣ)
    (h : ∀ z, zsh ι z ζ = (χ z : ℂ) • ζ) :
    ∀ z : ↥(Subgroup.center M), ∀ u ∈ sl ι ζ, sh z.val u = (χ z : ℂ) • u := by
  intro z u hu
  unfold sl at hu
  induction hu using Submodule.span_induction with
  | mem u hm =>
    obtain ⟨g,rfl⟩ := hm
    funext m
    change ζ (ι (m*z.val)*g) = (χ z : ℂ) * ζ (ι m*g)
    rw [Subgroup.mem_center_iff.mp z.property m, map_mul, mul_assoc]
    exact congrFun (h z) _
  | zero => rw [smul_zero];rfl
  | add _ _ _ _ hx hy =>
    rw [smul_add,←hx,←hy]
    rfl
  | smul a _ _ hx =>
    rw [smul_comm,←hx]
    rfl
lemma sl_ne (ι : M →* G) (f : G → ℂ) (hf : f ≠ 0) : sl ι f ≠ ⊥ := by
  intro h
  apply hf
  funext g
  have eq := (Submodule.eq_bot_iff _).mp h _ (ct_mem ι f g)
  simpa [ct] using congrFun eq 1

lemma scReps [TopologicalSpace G] [IsTopologicalGroup G]
    (P N K : Subgroup G) (ι : M →* G) (D : Set G)
    (hD : IsCompact D) (hK : IsOpen (K : Set G))
    (hP : ∀ g, ∃ p ∈ P, ∃ c ∈ D, g = p*c)
    (hN : ∀ p ∈ P, ∃ a ∈ N, ∃ m, p = a * ι m) :
    ∃ S : Finset G, ∀ g : G, ∃ t ∈ S, ∃ a ∈ N, ∃ m, ∃ b ∈ K, g = a * ι m * t * b := by
  classical
  let π : G → G ⧸ K := QuotientGroup.mk
  have hd : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK
  let S := π '' D
  have hS : S.Finite := (hD.image (show Continuous π from QuotientGroup.continuous_mk)).finite_of_discrete
  let _ : Fintype S := hS.fintype
  choose rep _hrep hrep using (fun i : S => (show ∃ y ∈ D, π y = i.val from i.property))
  refine ⟨Finset.univ.image rep, ?_⟩
  intro g
  obtain ⟨p,hp,c,hc,rfl⟩ := hP g
  obtain ⟨a,ha,m,rfl⟩ := hN p hp
  let i : S := ⟨π c, c, hc, rfl⟩
  have hk : (rep i)⁻¹ * c ∈ K := QuotientGroup.eq.mp (hrep i)
  refine ⟨rep i, Finset.mem_image_of_mem _ (Finset.mem_univ _), a, ha, m, _, hk, ?_⟩
  simp only [mul_assoc, mul_inv_cancel_left]

private theorem scFDsub {V : Type} [AddCommGroup V] [Module ℂ V]
    {U W : Submodule ℂ V} (h : U ≤ W) (hw : FiniteDimensional ℂ W) :
    FiniteDimensional ℂ U :=
  FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

lemma scFinite (N K : Subgroup G) (ι : M →* G) (φ : G → ℂ)
    (hS : ∃ S : Finset G, ∀ g : G, ∃ t ∈ S, ∃ a ∈ N, ∃ m, ∃ b ∈ K, g = a * ι m * t * b)
    (hnorm : ∀ m, ∀ a ∈ N, ι m * a * (ι m)⁻¹ ∈ N)
    (hl : ∀ a ∈ N, ∀ g, φ (a*g) = φ g) (hr : ∀ b ∈ K, ∀ g, φ (g*b) = φ g)
    (hf : ∀ g, FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun z : ↥(Subgroup.center M) => sh z.val (ct ι φ g))))) :
    ∀ f ∈ big ι φ, FiniteDimensional ℂ (zorb ι f) := by
  classical
  obtain ⟨S, hS⟩ := hS
  have hdecomp (g : G) : ∃ (i : S) (m : M), ∀ z : ↥(Subgroup.center M),
      φ (ι (m * z.val) * i.val) = φ (ι z.val * g) := by
    obtain ⟨t,ht,a,ha,m,b,hb,rfl⟩ := hS g
    refine ⟨⟨t,ht⟩,m,?_⟩
    intro z
    change φ (ι (m * z.val) * t) = _
    rw [← mul_assoc _ _ b, hr _ hb]
    calc
      _ = φ ((ι z.val * a * (ι z.val)⁻¹) * (ι (m * z.val) * t)) :=
        (hl _ (hnorm _ _ ha) _).symm
      _ = _ := by
        rw [Subgroup.mem_center_iff.mp z.property m, map_mul]
        simp only [mul_assoc, inv_mul_cancel_left]
  choose idx coord hcoord using hdecomp
  let W (i : S) := Submodule.span ℂ
      (Set.range (fun z : ↥(Subgroup.center M) => sh z.val (ct ι φ i.val)))
  have hw (i : S) : FiniteDimensional ℂ (W i) := hf i.val
  let Φ : (∀ i, W i) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun u g => (u (idx g)).val (coord g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hbase : FiniteDimensional ℂ (zorb ι φ) := by
    refine scFDsub ?_ (LinearMap.finiteDimensional_range Φ)
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    refine ⟨fun i => ⟨sh z.val (ct ι φ i.val), Submodule.subset_span ⟨z,rfl⟩⟩, ?_⟩
    exact funext (fun g => hcoord g z)
  intro f h
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨z,a,ha⟩ := h
    let R : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
      { toFun := fun u g => u (g * a)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let F := R.comp (zorb ι φ).subtype
    refine scFDsub ?_ (LinearMap.finiteDimensional_range F)
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    refine ⟨⟨zsh ι (z*w) φ, Submodule.subset_span ⟨z*w,rfl⟩⟩, ?_⟩
    funext g
    change φ (ι (z*w).val * (g*a)) = f (ι w.val * g)
    rw [ha, Subgroup.coe_mul, map_mul]
    simp only [mul_assoc]
  | zero =>
    refine scFDsub (W := ⊥) ?_ (by infer_instance)
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    refine scFDsub ?_ (Submodule.finite_sup (zorb ι f) (zorb ι g))
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact Submodule.add_mem_sup
      (show zsh ι z f ∈ zorb ι f from Submodule.subset_span ⟨z,rfl⟩)
      (show zsh ι z g ∈ zorb ι g from Submodule.subset_span ⟨z,rfl⟩)
  | smul c f _ hf =>
    refine scFDsub ?_ hf
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact (zorb ι f).smul_mem c (show zsh ι z f ∈ zorb ι f from Submodule.subset_span ⟨z,rfl⟩)

lemma scBig [TopologicalSpace G] [IsTopologicalGroup G]
    (N K : Subgroup G) (ι : M →* G) (C : Submodule ℂ (M → ℂ)) (φ : G → ℂ)
    (hK : IsOpen (K : Set G))
    (hnorm : ∀ m, ∀ a ∈ N, ι m * a * (ι m)⁻¹ ∈ N)
    (hl : ∀ a ∈ N, ∀ g, φ (a*g) = φ g) (hr : ∀ b ∈ K, ∀ g, φ (g*b) = φ g)
    (hs : stable C) (hc : ∀ g, ct ι φ g ∈ C) :
    ∀ f ∈ big ι φ, (∀ g, ct ι f g ∈ C) ∧ (∀ a ∈ N, ∀ g, f (a*g) = f g) ∧
      ∃ L : Subgroup G, IsOpen (L : Set G) ∧ ∀ b ∈ L, ∀ g, f (g*b) = f g := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨z,a,ha⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro g
      have he : ct ι f g = sh z.val (ct ι φ (g*a)) := by
        funext m
        change f (ι m * g) = φ (ι (m * z.val) * (g*a))
        rw [ha, Subgroup.mem_center_iff.mp z.property m, map_mul]
        simp only [mul_assoc]
      rw [he]
      exact hs _ _ (hc _)
    · intro u hu g
      rw [ha, ha, ← hl _ (hnorm z.val u hu) (ι z.val * g * a)]
      simp only [mul_assoc, inv_mul_cancel_left]
    · refine ⟨K.comap (MulAut.conj a⁻¹).toMonoidHom, ?_, ?_⟩
      · change IsOpen ((fun b => a⁻¹ * b * (a⁻¹)⁻¹) ⁻¹' (K : Set G))
        exact hK.preimage (by fun_prop)
      · intro b hb g
        change a⁻¹ * b * (a⁻¹)⁻¹ ∈ K at hb
        rw [inv_inv] at hb
        rw [ha, ha, ← hr _ hb (ι z.val * g * a)]
        simp only [mul_assoc, mul_inv_cancel_left]
  | zero =>
    refine ⟨fun _ => C.zero_mem, fun _ _ _ => rfl, ⊤, ?_, fun _ _ _ => rfl⟩
    exact isOpen_univ
  | add f g _ _ h1 h2 =>
    obtain ⟨hc1,hl1,L,hL,hr1⟩ := h1
    obtain ⟨hc2,hl2,R,hR,hr2⟩ := h2
    refine ⟨fun y => C.add_mem (hc1 y) (hc2 y), ?_, L ⊓ R, hL.inter hR, ?_⟩
    · intro a ha y
      simp only [Pi.add_apply, hl1 a ha, hl2 a ha]
    · intro b hb y
      simp only [Pi.add_apply, hr1 b hb.1, hr2 b hb.2]
  | smul c f _ h =>
    obtain ⟨hc1,hl1,L,hL,hr1⟩ := h
    refine ⟨fun y => C.smul_mem c (hc1 y), ?_, L, hL, ?_⟩
    · intro a ha y
      simp only [Pi.smul_apply, hl1 a ha]
    · intro b hb y
      simp only [Pi.smul_apply, hr1 b hb]

lemma scRepsCut (N K : Subgroup G) (ι : M →* G) (φ : G → ℂ) (S : Finset G)
    (hS : ∀ g : G, ∃ t ∈ S, ∃ a ∈ N, ∃ m, ∃ b ∈ K, g = a * ι m * t * b)
    (hnorm : ∀ m, ∀ a ∈ N, ι m * a * (ι m)⁻¹ ∈ N)
    (hl : ∀ a ∈ N, ∀ g, φ (a*g) = φ g) (hr : ∀ b ∈ K, ∀ g, φ (g*b) = φ g) :
    ∀ g, ∃ t ∈ S, ∃ m, ct ι φ g = sh m (ct ι φ t) := by
  intro g
  obtain ⟨t,ht,a,ha,m,b,hb,rfl⟩ := hS g
  refine ⟨t,ht,m,?_⟩
  funext u
  change φ (ι u * (a * ι m * t * b)) = φ (ι (u * m) * t)
  rw [← mul_assoc _ _ b, hr _ hb, ← hl _ (hnorm u _ ha) (ι (u*m) * t), map_mul]
  simp only [mul_assoc, inv_mul_cancel_left]

lemma scOneProj (V : Submodule ℂ (M → ℂ)) (hs : stable V)
    (he : V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧ simple T ∧ u ∈ T}) (hne : V ≠ ⊥) : ∃ p, proj V p := by
  classical
  let D : Set (Set (Submodule ℂ (M → ℂ))) :=
    {d | sSupIndep d ∧ ∀ T ∈ d, T ≤ V ∧ simple T}
  have hz : ∃ d, Maximal (fun d => d ∈ D) d := by
    apply zorn_subset
    intro c hc hchain
    refine ⟨⋃ i : c, i.val, ⟨?_, ?_⟩, ?_⟩
    · apply sSupIndep_iUnion_of_directed
      · intro i j
        obtain ⟨a, ha, hi, hj⟩ := hchain.directedOn i.val i.property j.val j.property
        exact ⟨⟨a,ha⟩, hi, hj⟩
      · exact fun i => (hc i.property).1
    · intro T hT
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hT
      exact (hc i.property).2 T hi
    · exact fun a ha T hT => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hT⟩
  obtain ⟨d, hd⟩ := hz
  have hi : sSupIndep d := hd.1.1
  have hdT : ∀ T ∈ d, T ≤ V ∧ simple T := hd.1.2
  have hstable (e : Set (Submodule ℂ (M → ℂ))) (h : e ⊆ d) :
      stable (sSup e) := by
    rw [sSup_eq_iSup']
    intro b u hu
    refine Submodule.iSup_induction _ (motive := fun u => sh b u ∈ _) hu ?_ ?_ ?_
    · intro i u hu
      exact (le_iSup (fun i : e => i.val) i : i.val ≤ _) ((hdT _ (h i.property)).2.2.1 b _ hu)
    · exact Submodule.zero_mem _
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  have hv : sSup d = V := by
    apply le_antisymm (sSup_le fun T hT => (hdT T hT).1)
    rw [he]
    apply Submodule.span_le.mpr
    rintro u ⟨T, hTV, hT, hu⟩
    have hstab : stable (T ⊓ sSup d) :=
      fun b u hu => ⟨hT.2.1 b _ hu.1, hstable d (Set.Subset.refl _) b _ hu.2⟩
    rcases hT.2.2 _ inf_le_left hstab with ht | ht
    · have hdis : Disjoint T (sSup d) := disjoint_iff.mpr ht
      have hn : insert T d ∈ D := by
        constructor
        · intro U hU
          rcases Set.mem_insert_iff.mp hU with rfl | huD
          · apply hdis.mono_right
            apply sSup_le_sSup
            intro A hA
            exact (Set.mem_insert_iff.mp hA.1).resolve_left hA.2
          · by_cases hut : T = U
            · subst T
              rw [Set.insert_eq_of_mem huD]
              exact hi huD
            · rw [Set.insert_sdiff_of_notMem d (show T ∉ ({U} : Set _) from hut),
                sSup_insert, sup_comm]
              exact (hi huD).disjoint_sup_right_of_disjoint_sup_left
                (hdis.symm.mono_left (sup_le (le_sSup huD)
                  (sSup_le_sSup (Set.sdiff_subset))))
        · intro U hU
          rcases Set.mem_insert_iff.mp hU with rfl | hU
          · exact ⟨hTV,hT⟩
          · exact hdT _ hU
      exact Submodule.mem_sSup_of_mem (hd.2 hn (Set.subset_insert T d)
        (Set.mem_insert T d)) hu
    · exact (show T ≤ sSup d from ht ▸ inf_le_right) hu
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let B : d → Submodule ℂ (M → ℂ) := fun i => sSup (d \ {i.val})
  have hsum (i : d) : i.val ⊔ B i = V := by
    unfold B
    rw [← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem i.property, hv]
  have hcomp (i : d) : IsCompl i.val (B i ⊔ W) := by
    refine ⟨(hi i.property).disjoint_sup_right_of_disjoint_sup_left ?_, ?_⟩
    · change Disjoint (i.val ⊔ B i) W
      rw [hsum]
      exact hW.disjoint
    · rw [codisjoint_iff, ← sup_assoc, hsum]
      exact hW.sup_eq_top
  let p : d → Module.End ℂ (M → ℂ) :=
    fun i => i.val.projection (B i ⊔ W) (hcomp i)
  have hleft (i : d) (u) (hu : u ∈ i.val) : p i u = u :=
    Submodule.projection_apply_left (hcomp i) ⟨u,hu⟩
  have hright (i : d) (u) (hu : u ∈ B i) : p i u = 0 :=
    Submodule.projection_apply_right (hcomp i)
      ⟨u, (le_sup_left : B i ≤ B i ⊔ W) hu⟩
  have good (i : d) : proj V (p i) := by
    obtain ⟨hiv, hsi⟩ := hdT i.val i.property
    refine ⟨i.val, hiv, hsi, hleft i, ?_⟩
    intro u hu
    rw [← hsum i] at hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add, hleft i _ hv, hright i _ hw, add_zero]
    refine ⟨hv, fun b => ?_⟩
    change p i (sh b v + sh b w) = sh b v
    rw [map_add, hleft i _ (hsi.2.1 _ _ hv),
      hright i _ (hstable _ Set.sdiff_subset b _ hw), add_zero]
  have hdn : d.Nonempty := by
    by_contra hd0
    apply hne
    rw [← hv, Set.not_nonempty_iff_eq_empty.mp hd0, sSup_empty]
  obtain ⟨T,hT⟩ := hdn
  exact ⟨p ⟨T,hT⟩, good _⟩

lemma scEnd [TopologicalSpace G] (ι : M →* G) (N L : Subgroup G) (ζ : G → ℂ)
    (p : Module.End ℂ (M → ℂ)) (T : Submodule ℂ (M → ℂ))
    (hnorm : ∀ m, ∀ a ∈ N, ι m * a * (ι m)⁻¹ ∈ N)
    (hl : ∀ a ∈ N, ∀ g, ζ (a*g) = ζ g)
    (hr : ∀ b ∈ L, ∀ g, ζ (g*b) = ζ g)
    (ht : simple T)
    (hp : ∀ u ∈ sl ι ζ, p u ∈ T ∧ ∀ b, p (sh b u) = sh b (p u))
    (hne : project ι p ζ ≠ 0) :
    let ψ := project ι p ζ
    (∀ g, ct ι ψ g = p (ct ι ζ g)) ∧ sl ι ψ = T ∧
    (∀ b ∈ L, ∀ g, ζ (g*b) = ζ g ∧ ψ (g*b) = ψ g) ∧
    (∀ a ∈ N, ∀ g, ζ (a*g) = ζ g ∧ ψ (a*g) = ψ g) ∧
    ∀ a ∈ N, ∀ m g, ct ι ψ (a * ι m * g) = sh m (ct ι ψ g) := by
  intro ψ
  have hct (f : G → ℂ) (g : G) : ct ι f g ∈ sl ι f :=
    Submodule.subset_span (Set.mem_range_self g)
  have hsh (f : G → ℂ) (b : M) (g : G) :
      ct ι f (ι b * g) = sh b (ct ι f g) := by
    funext m
    simp only [ct, sh, map_mul, mul_assoc]
  have hleft (a : G) (ha : a ∈ N) (g : G) : ct ι ζ (a*g) = ct ι ζ g := by
    funext m
    change ζ (ι m * (a*g)) = ζ (ι m * g)
    rw [← hl _ (hnorm m a ha) (ι m * g)]
    simp [mul_assoc]
  have hc (g : G) : ct ι ψ g = p (ct ι ζ g) := by
    funext m
    change p (ct ι ζ (ι m * g)) 1 = p (ct ι ζ g) m
    rw [hsh, (hp _ (hct ζ g)).2]
    simp [sh]
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · have hle : sl ι ψ ≤ T := by
      apply Submodule.span_le.mpr
      rintro u ⟨g, rfl⟩
      rw [hc]
      exact (hp _ (hct ζ g)).1
    have hs : stable (sl ι ψ) := by
      intro b u hu
      unfold sl at hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨g, rfl⟩ := hu
        rw [← hsh]
        exact hct _ _
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx => exact Submodule.smul_mem _ a hx
    rcases ht.2.2 _ hle hs with h0 | h0
    · exfalso
      apply hne
      change ψ = 0
      funext g
      have hz := hct ψ g
      rw [h0, Submodule.mem_bot] at hz
      simpa [ct] using congrFun hz 1
    · exact h0
  · intro b hb g
    refine ⟨hr b hb g, ?_⟩
    have hh : ct ι ζ (g * b) = ct ι ζ g := by
      funext m
      exact (congrArg ζ (mul_assoc (ι m) g b).symm).trans (hr b hb _)
    change p (ct ι ζ (g * b)) 1 = p (ct ι ζ g) 1
    rw [hh]
  · intro a ha g
    refine ⟨hl a ha g, ?_⟩
    change p (ct ι ζ (a * g)) 1 = p (ct ι ζ g) 1
    rw [hleft _ ha]
  · intro a ha m g
    rw [mul_assoc, hc, hleft _ ha, ← hc, hsh]

namespace Centre
open Module
variable (ι : M →* G) (π : Representation ℂ G X)

noncomputable def rt (u : G) : Module.End ℂ (G → ℂ) where
  toFun f g := f (g * u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def rr {I : Type} [Fintype I] (b : I → G) (a : I → ℂ) :
    Module.End ℂ (G → ℂ) := ∑ i, a i • rt (b i)

lemma rr_apply {I : Type} [Fintype I] (b : I → G) (a : I → ℂ) (f : G → ℂ) (g : G) :
    rr b a f g = ∑ i, a i * f (g * b i) := by
  simp [rr, LinearMap.sum_apply, Finset.sum_apply, rt]

lemma carry_rr {x : X} {f : G → ℂ} (hf : carries π x f)
    {I : Type} [Fintype I] (b : I → G) (a : I → ℂ) :
    carries π (∑ i, a i • π (b i) x) (rr b a f) := by
  classical
  intro n c d h
  let e := (Fintype.equivFin (Fin n × I)).symm
  have h0 (g : G) : ∑ j, (d (e j).1 * a (e j).2) * f (g * (c (e j).1 * b (e j).2)) = 0 := by
    rw [Fintype.sum_equiv e _ (fun p ↦ (d p.1 * a p.2) * f (g * (c p.1 * b p.2)))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    simpa only [rr_apply, Finset.mul_sum, mul_assoc] using h g
  have hz := hf _ (fun j ↦ c (e j).1 * b (e j).2) (fun j ↦ d (e j).1 * a (e j).2) h0
  rw [Fintype.sum_equiv e _ (fun p ↦ (d p.1 * a p.2) • π (c p.1 * b p.2) x)
    (fun _ ↦ rfl), Fintype.sum_prod_type] at hz
  simpa only [map_sum, map_smul, Finset.smul_sum, map_mul, mul_apply_eq_comp,
    mul_smul] using hz

lemma translate_to {y : X} {f : G → ℂ}
    (hirr : ∀ v : X, v ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a v)) = ⊤)
    (hy : y ≠ 0) (hf : carries π y f) (x : X) :
    ∃ (I : Type) (_ : Fintype I) (b : I → G) (a : I → ℂ), carries π x (rr b a f) := by
  classical
  have hx : x ∈ Submodule.span ℂ (Set.range (fun a => π a y)) := by
    rw [hirr y hy]; exact Submodule.mem_top
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  refine ⟨↥l.support, inferInstance, fun i ↦ i.val, fun i ↦ l i.val, ?_⟩
  have he : ∑ i : ↥l.support, l i.val • π i.val y = x := by
    change ∑ i ∈ l.support.attach, l i.val • π i.val y = x
    rw [Finset.sum_attach l.support (fun i ↦ l i • π i y)]
    exact hl
  rw [← he]
  exact carry_rr π hf _ _

noncomputable def lt (z : Subgroup.center M) : Module.End ℂ (G → ℂ) where
  toFun f g := f (ι z.val * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma lt_mul (a b : Subgroup.center M) (f : G → ℂ) :
    lt ι a (lt ι b f) = lt ι (b*a) f := by
  funext g
  change f (ι b.val * (ι a.val * g)) = f (ι (b.val * a.val) * g)
  rw [map_mul, mul_assoc]

lemma lt_rr {I : Type} [Fintype I] (b : I → G) (a : I → ℂ) (z : Subgroup.center M)
    (f : G → ℂ) : lt ι z (rr b a f) = rr b a (lt ι z f) := by
  funext g
  change rr b a f (ι z.val * g) = _
  simp only [rr_apply, lt, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]

noncomputable def orb (f : G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range (fun z ↦ lt ι z f))

lemma mem_orb (z : Subgroup.center M) (f : G → ℂ) : lt ι z f ∈ orb ι f :=
  Submodule.subset_span ⟨z, rfl⟩

lemma self_orb (f : G → ℂ) : f ∈ orb ι f := by
  simpa [lt] using mem_orb ι 1 f

lemma orbit_map (f : G → ℂ) (T : Module.End ℂ (G → ℂ))
    (hT : ∀ z, lt ι z (T f) = T (lt ι z f)) : orb ι (T f) = (orb ι f).map T := by
  rw [orb,orb,Submodule.map_span,← Set.range_comp]
  congr 2
  funext z
  exact hT z

lemma small_rank {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] W) (v : V) (hv : v ≠ 0) (hz : T v = 0) :
    finrank ℂ (LinearMap.range T) < finrank ℂ V := by
  have hn : Nontrivial (LinearMap.ker T) :=
    ⟨⟨⟨v,hz⟩,0,fun he ↦ hv (congrArg (fun u : LinearMap.ker T ↦ u.val) he)⟩⟩
  have hr := T.finrank_range_add_finrank_ker
  have hk : 0 < finrank ℂ (LinearMap.ker T) := Module.finrank_pos_iff.mpr hn
  omega

lemma strict (f : G → ℂ) (T : Module.End ℂ (G → ℂ))
    (hT : ∀ z, lt ι z (T f) = T (lt ι z f))
    (hfin : FiniteDimensional ℂ (orb ι f)) (v : G → ℂ) (hv : v ∈ orb ι f)
    (hv0 : v ≠ 0) (hz : T v = 0) :
    finrank ℂ (orb ι (T f)) < finrank ℂ (orb ι f) := by
  rw [orbit_map ι f T hT, ← LinearMap.range_domRestrict]
  exact small_rank _ ⟨v,hv⟩ (fun he ↦ hv0 (congrArg (fun u : orb ι f ↦ u.val) he)) hz

lemma big_self (φ : G → ℂ) : φ ∈ big ι φ :=
  Submodule.subset_span ⟨1,1,fun g ↦ by simp⟩

lemma big_lt (φ : G → ℂ) (z : Subgroup.center M) (f : G → ℂ) (hf : f ∈ big ι φ) :
    lt ι z f ∈ big ι φ := by
  have hle : big ι φ ≤ (big ι φ).comap (lt ι z) := by
    apply Submodule.span_le.mpr
    rintro u ⟨w,b,hu⟩
    change lt ι z u ∈ big ι φ
    refine Submodule.subset_span ⟨w*z,b,fun g ↦ ?_⟩
    change u (ι z.val * g) = φ (ι (w.val * z.val) * g * b)
    simp only [hu,map_mul,mul_assoc]
  exact hle hf

lemma big_rr (φ : G → ℂ) {I : Type} [Fintype I] (b : I → G) (a : I → ℂ)
    (f : G → ℂ) (hf : f ∈ big ι φ) : rr b a f ∈ big ι φ := by
  rw [rr,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have hle : big ι φ ≤ (big ι φ).comap (rt (b i)) := by
    apply Submodule.span_le.mpr
    rintro u ⟨w,t,hu⟩
    change rt (b i) u ∈ big ι φ
    refine Submodule.subset_span ⟨w,b i * t,fun g ↦ ?_⟩
    change u (g * b i) = _
    simp only [hu, mul_assoc]
  exact hle hf

lemma orb_lt (f : G → ℂ) (z : Subgroup.center M) :
    ∀ v ∈ orb ι f, lt ι z v ∈ orb ι f := by
  have hle : orb ι f ≤ (orb ι f).comap (lt ι z) := by
    apply Submodule.span_le.mpr
    rintro u ⟨w,rfl⟩
    change lt ι z (lt ι w f) ∈ orb ι f
    rw [lt_mul]
    exact mem_orb _ _ _
  exact fun _ hv ↦ hle hv

lemma nonzero (x : X) (hx : x ≠ 0) (f : G → ℂ) (hf : carries π x f) : f ≠ 0 := by
  rintro rfl
  apply hx
  simpa using hf 1 (fun _ ↦ 1) (fun _ ↦ 1) (by simp)

lemma alternative (x : X)
    (hi : ∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤)
    (φ f : G → ℂ) (hf : f ∈ big ι φ) (hc : carries π x f)
    (D : Module.End ℂ (G → ℂ))
    (hn : ¬ carries π x (D f)) :
    ∃ T : Module.End ℂ (G → ℂ), T f ∈ big ι φ ∧ carries π x (T f) ∧
      (∀ z, lt ι z (T f) = T (lt ι z f)) ∧ T (D f) = 0 := by
  classical
  unfold carries at hn
  push Not at hn
  obtain ⟨n,b,a,h0,hy⟩ := hn
  have hdf : rr b a (D f) = 0 := by
    funext g
    rw [rr_apply]
    exact h0 g
  obtain ⟨I,inst,c,d,ht⟩ := translate_to π hi hy (carry_rr π hc b a) x
  refine ⟨(rr c d).comp (rr b a),big_rr ι φ c d _ (big_rr ι φ b a _ hf),ht,?_,?_⟩
  · intro z
    simp only [LinearMap.comp_apply,lt_rr]
  · simp only [LinearMap.comp_apply,hdf,map_zero]

lemma eig (x : X)
    (hi : ∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤)
    (hx : x ≠ 0) (φ f : G → ℂ) (hf : f ∈ big ι φ) (hc : carries π x f)
    (hfin : FiniteDimensional ℂ (orb ι f))
    (hmin : ∀ u ∈ big ι φ, carries π x u → finrank ℂ (orb ι f) ≤ finrank ℂ (orb ι u))
    (z : Subgroup.center M) : ∃ c : ℂ, lt ι z f = c • f := by
  classical
  have hfn := nonzero π x hx f hc
  have ht : Nontrivial (orb ι f) :=
    ⟨⟨⟨f,self_orb ι f⟩,0,fun he ↦ hfn (congrArg (fun u : orb ι f ↦ u.val) he)⟩⟩
  let E : Module.End ℂ (orb ι f) := (lt ι z).restrict (orb_lt ι f z)
  obtain ⟨c, hc'⟩ := E.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc'.exists_hasEigenvector
  let D : Module.End ℂ (G → ℂ) := lt ι z - c • LinearMap.id
  have hD (u : G → ℂ) : D u = lt ι z u - c • u := rfl
  have hDmem : D f ∈ orb ι f :=
    (orb ι f).sub_mem (mem_orb ι z f) ((orb ι f).smul_mem c (self_orb ι f))
  have hDv : D v.val = 0 := by
    rw [hD, sub_eq_zero]
    exact congrArg (fun u : orb ι f ↦ u.val) hv.apply_eq_smul
  have hvn : v.val ≠ 0 := fun h ↦ (Module.End.hasEigenvector_iff.mp hv).2 (Subtype.ext h)
  refine ⟨c, ?_⟩
  by_contra hh
  have hdn : D f ≠ 0 := sub_ne_zero.mpr hh
  by_cases hd : carries π x (D f)
  · have hdφ : D f ∈ big ι φ :=
      (big ι φ).sub_mem (big_lt ι φ z f hf) ((big ι φ).smul_mem c hf)
    apply (hmin (D f) hdφ hd).not_gt
    apply strict ι f D _ hfin v.val v.property hvn hDv
    intro w
    rw [hD, hD, map_sub, map_smul,lt_mul,lt_mul,show w * z = z * w from Subtype.ext (Subgroup.mem_center_iff.mp z.property w.val)]
  · obtain ⟨T,htm,htc,htt,htd⟩ := alternative ι π x hi φ f hf hc D hd
    exact (hmin (T f) htm htc).not_gt (strict ι f T htt hfin (D f) hDmem hdn htd)

lemma character (f : G → ℂ) (hf : f ≠ 0) (he : ∀ z, ∃ c : ℂ, lt ι z f = c • f) :
    ∃ χ : ↥(Subgroup.center M) →* ℂˣ, ∀ z, lt ι z f = (χ z : ℂ) • f := by
  classical
  choose c hc using he
  have hu : lt ι 1 f = f := by funext g; simp [lt]
  have h1 : c 1 = 1 := by
    apply smul_left_injective ℂ hf
    dsimp only
    rw [← hc,hu,one_smul]
  have hm (a b : Subgroup.center M) : c (a*b) = c a * c b := by
    apply smul_left_injective ℂ hf
    dsimp only
    rw [← hc,← lt_mul, hc, map_smul, hc, mul_smul]
  let χ : ↥(Subgroup.center M) →* ℂˣ :=
    { toFun := fun z ↦ ⟨c z,c z⁻¹,by rw [←hm,mul_inv_cancel,h1],by rw [←hm,inv_mul_cancel,h1]⟩
      map_one' := Units.ext h1
      map_mul' := fun a b ↦ Units.ext (hm a b) }
  exact ⟨χ,hc⟩

end Centre

open Centre Module

lemma scCenter (ι : M →* G) (π : Representation ℂ G X) (x : X) (φ : G → ℂ)
    (hi : ∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤)
    (hx : x ≠ 0) (hc : carries π x φ)
    (hfin : ∀ f ∈ big ι φ, FiniteDimensional ℂ (zorb ι f)) :
    ∃ (χ : ↥(Subgroup.center M) →* ℂˣ) (ζ : G → ℂ), ζ ∈ big ι φ ∧ ζ ≠ 0 ∧ carries π x ζ ∧
      ∀ z, zsh ι z ζ = (χ z : ℂ) • ζ := by
  classical
  let P := fun n : ℕ ↦ ∃ f ∈ big ι φ, carries π x f ∧ finrank ℂ (orb ι f) = n
  have hP : ∃ n, P n := ⟨_,φ,big_self ι φ,hc,rfl⟩
  obtain ⟨f,hf,hc',he⟩ := Nat.find_spec hP
  have hmin : ∀ u ∈ big ι φ, carries π x u → finrank ℂ (orb ι f) ≤ finrank ℂ (orb ι u) :=
    fun u hu hv ↦ he.symm ▸ Nat.find_min' hP ⟨u,hu,hv,rfl⟩
  have hfn := nonzero π x hx f hc'
  obtain ⟨χ,hχ⟩ := character ι f hfn (eig ι π x hi hx φ f hf hc' (hfin f hf) hmin)
  exact ⟨χ,f,hf,hfn,hc',hχ⟩

lemma ct_rr (ι : M →* G) {I : Type} [Fintype I] (b : I → G) (a : I → ℂ)
    (f : G → ℂ) (g : G) :
    ct ι (rr b a f) g = ∑ i, a i • ct ι f (g * b i) := by
  funext m
  simp only [ct,rr_apply, Finset.sum_apply, Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma sl_rr (ι : M →* G) {I : Type} [Fintype I] (b : I → G) (a : I → ℂ)
    (f : G → ℂ) : sl ι (rr b a f) ≤ sl ι f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  rw [ct_rr]
  exact Submodule.sum_mem _ fun _ _ ↦ (sl ι f).smul_mem _ (ct_mem _ _ _)

lemma scCarries (ι : M →* G) (π : Representation ℂ G X) (x : X) (φ f : G → ℂ)
    (hi : ∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤)
    (hf : f ∈ big ι φ) (hc : carries π x f)
    (hmin : ∀ g ∈ big ι φ, carries π x g → sl ι g ≤ sl ι f → sl ι f ≤ sl ι g)
    (p : Module.End ℂ (M → ℂ)) (hp : proj (sl ι f) p) : carries π x (project ι p f) := by
  classical
  obtain ⟨T,hT,hs,hid,hp'⟩ := hp
  have hct (g : G) : ct ι (project ι p f) g = p (ct ι f g) := by
    funext m
    have he : ct ι f (ι m * g) = sh m (ct ι f g) := by
      funext j
      simp only [ct,sh,map_mul,mul_assoc]
    change p (ct ι f (ι m * g)) 1 = _
    rw [he,(hp' _ (ct_mem ι f g)).2 m]
    simp only [sh,one_mul]
  intro n b a h0
  by_contra hy
  have hker (g : G) : p (ct ι (rr b a f) g) = 0 := by
    have hz : rr b a (project ι p f) = 0 := by
      funext t
      rw [rr_apply]
      exact h0 t
    rw [ct_rr,map_sum]
    simp only [map_smul,← hct]
    rw [← ct_rr,hz]
    rfl
  obtain ⟨I,inst,c,d,ht⟩ := translate_to π hi hy (carry_rr π hc b a) x
  let F := rr c d (rr b a f)
  have hb : F ∈ big ι φ := big_rr ι φ c d _ (big_rr ι φ b a f hf)
  have hle : sl ι F ≤ sl ι f := (sl_rr ι c d _).trans (sl_rr ι b a f)
  have hpk : sl ι F ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    apply LinearMap.mem_ker.mpr
    simp only [F, ct_rr ι c d,map_sum,map_smul,hker,smul_zero,Finset.sum_const_zero]
  apply hs.1
  apply le_bot_iff.mp
  intro u hu
  have hz := LinearMap.mem_ker.mp (hpk (hmin F hb ht hle (hT hu)))
  rw [hid u hu] at hz
  rw [Submodule.mem_bot]
  exact hz

end SourceProjection

open SourceProjection

set_option maxHeartbeats 1000000 in
theorem Conjectures.LanglandsBridges.V3SourceCentralSocleLeviProjection : (by
  classical
  exact
    ∀ (G M X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group M] [AddCommGroup X] [Module ℂ X]
      (P N K : Subgroup G) (ι : M →* G) (D : Set G)
      (C : Submodule ℂ (M → ℂ)) (φ : G → ℂ) (π : Representation ℂ G X) (x : X),
    let Z := Subgroup.center M
    let shift := fun (b : M) (u : M → ℂ) => fun m => u (m*b)
    let stable := fun (V : Submodule ℂ (M → ℂ)) => ∀ b u, u ∈ V → shift b u ∈ V
    let scalar := fun (χ : ↥Z →* ℂˣ) (V : Submodule ℂ (M → ℂ)) =>
      ∀ z : ↥Z, ∀ u ∈ V, shift z.val u = (χ z : ℂ) • u
    let simple := fun (T : Submodule ℂ (M → ℂ)) => T ≠ ⊥ ∧ stable T ∧
      ∀ U : Submodule ℂ (M → ℂ), U ≤ T → stable U → U = ⊥ ∨ U = T
    let cut := fun (f : G → ℂ) (g : G) (m : M) => f (ι m * g)
    let slices := fun f => Submodule.span ℂ (Set.range (cut f))
    let carries := fun (f : G → ℂ) => ∀ (n : ℕ) (b : Fin n → G) (a : Fin n → ℂ),
      (∀ g, ∑ i, a i * f (g * b i) = 0) → ∑ i, a i • π (b i) x = 0
    IsCompact D → IsOpen (K : Set G) →
    (∀ g, ∃ p ∈ P, ∃ c ∈ D, g = p*c) →
    (∀ p ∈ P, ∃ a ∈ N, ∃ m, p = a * ι m) →
    (∀ m, ∀ a ∈ N, ι m * a * (ι m)⁻¹ ∈ N) →
    (∀ a ∈ N, ∀ g, φ (a*g) = φ g) → (∀ b ∈ K, ∀ g, φ (g*b) = φ g) →
    stable C → (∀ g, cut φ g ∈ C) →
    (∀ u ∈ C, FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun z : ↥Z => shift z.val u)))) →
    (∀ (χ : ↥Z →* ℂˣ) (V : Submodule ℂ (M → ℂ)), V ≤ C → stable V → scalar χ V →
      V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧ simple T ∧ u ∈ T}) →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤) →
    x ≠ 0 → carries φ →
    ∃ (χ : ↥Z →* ℂˣ) (ζ ψ : G → ℂ) (T : Submodule ℂ (M → ℂ))
      (p : Module.End ℂ (M → ℂ)) (L : Subgroup G),
      ζ ∈ Submodule.span ℂ {f : G → ℂ | ∃ (z : ↥Z) (a : G), ∀ g, f g = φ (ι z.val * g * a)} ∧
      ζ ≠ 0 ∧ carries ζ ∧ slices ζ ≤ C ∧ scalar χ (slices ζ) ∧
      T ≤ slices ζ ∧ simple T ∧ scalar χ T ∧
      (∀ u ∈ T, p u = u) ∧ (∀ u ∈ slices ζ, p u ∈ T ∧ ∀ b, p (shift b u) = shift b (p u)) ∧
      (∀ g, cut ψ g = p (cut ζ g)) ∧ slices ψ = T ∧ ψ ≠ 0 ∧ carries ψ ∧
      IsOpen (L : Set G) ∧ (∀ b ∈ L, ∀ g, ζ (g*b) = ζ g ∧ ψ (g*b) = ψ g) ∧
      (∀ a ∈ N, ∀ g, ζ (a*g) = ζ g ∧ ψ (a*g) = ψ g) ∧
      ∀ a ∈ N, ∀ m g, cut ψ (a * ι m * g) = shift m (cut ψ g)) := by
  classical
  intro G M X _ _ _ _ _ _ P N K ι D C φ π x Z shift stb scalar simpT cut slices car hD hK hP hN hnorm hl hr hs hc hf hsemi hi hx hcarry
  have hbig := scBig N K ι C φ hK hnorm hl hr hs hc
  have hfin := scFinite N K ι φ (scReps P N K ι D hD hK hP hN) hnorm hl hr
    (fun g => hf _ (hc g))
  obtain ⟨χ,f,fb,_,fc,fs⟩ := scCenter ι π x φ hi hx hcarry hfin
  obtain ⟨fC,fl,K',hK',fr⟩ := hbig f fb
  have hVC : sl ι f ≤ C := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact fC g)
  have hVS := sl_scalar ι f χ fs
  have hve := hsemi χ (sl ι f) hVC (sl_stable ι f) hVS
  obtain ⟨S,hS⟩ := scReps P N K' ι D hD hK' hP hN
  obtain ⟨U,hU,hmin,hSU⟩ := coverReps (sl ι f) hve (S.image (ct ι f))
    (by intro u hu; obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hu; exact ct_mem _ _ _)
  have hvu : sl ι f ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨t,ht,m,em⟩ := scRepsCut N K' ι f S hS hnorm fl fr g
    rw [em]
    exact hU _ _ (hSU _ (Finset.mem_image_of_mem _ ht))
  let A : Set (Submodule ℂ (M → ℂ)) := {V | ∃ u ∈ big ι φ, carries π x u ∧ sl ι u ≤ sl ι f ∧ V = sl ι u}
  obtain ⟨_,⟨ζ,hζ,hcζ,hζf,rfl⟩,hm⟩ := hmin A ⟨_, f, fb, fc, le_rfl, rfl⟩
    (by rintro _ ⟨u,_,_,_,rfl⟩; exact sl_stable _ _)
  have hzm : ∀ g ∈ big ι φ, carries π x g → sl ι g ≤ sl ι ζ → sl ι ζ ≤ sl ι g := by
    intro g hg hcg hle u hu
    exact hm (sl ι g) ⟨g,hg,hcg,hle.trans hζf,rfl⟩ hle u (hvu (hζf hu)) hu
  have hnz := Centre.nonzero π x hx ζ hcζ
  have hzs : scalar χ (sl ι ζ) := fun z u hu => hVS z u (hζf hu)
  have hzc := hζf.trans hVC
  have hsζ := sl_stable ι ζ
  obtain ⟨p,hp⟩ := scOneProj _ hsζ (hsemi χ _ hzc hsζ hzs) (sl_ne ι ζ hnz)
  have hpc := scCarries ι π x φ ζ hi hζ hcζ hzm p hp
  have hpn := Centre.nonzero π x hx _ hpc
  obtain ⟨T,hT,ht,hfix,hpr⟩ := hp
  obtain ⟨_,hlζ,L,hL,hrζ⟩ := hbig ζ hζ
  obtain ⟨h1,h2,h3,h4,h5⟩ := scEnd ι N L ζ p T hnorm hlζ hrζ ht hpr hpn
  exact ⟨χ,ζ,project ι p ζ,T,p,L,hζ,hnz,hcζ,hzc,hzs,hT,ht,
    fun z u hu => hzs z u (hT hu),hfix,hpr,h1,h2,hpn,hpc,hL,h3,h4,h5⟩
