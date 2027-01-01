import Mathlib
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridges.V4SlFiniteInertiaExceptions
open ResearchSupport.Defs.Ramanujan.C3.FrobWork
open Filter Topology
open scoped Pointwise
namespace InTf
noncomputable section
abbrev B (F : Type) [Field F] := AlgebraicClosure F
abbrev G (F : Type) [Field F] := B F ≃ₐ[F] B F
abbrev P (F : Type) [Field F] := {v : ValuationSubring F // IsDiscreteValuationRing v}
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
abbrev Iner (F : Type) [Field F] (V : ValuationSubring (B F)) := (V.inertiaSubgroup F).map (V.decompositionSubgroup F).subtype
def C (p : ℕ) (x : B F) := ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
def deg (p : ℕ) (s : G F) (d : ℕ) := ∀ x : B F, C p x → (s⁻¹) x = x ^ (p ^ d)
def geo (p : ℕ) (F : Type) [Field F] := {s : G F | ∀ x : B F, C p x → s x = x}
def W (p : ℕ) (F : Type) [Field F] := {s : G F | ∃ d, deg p s d ∨ deg p s⁻¹ d}
def fr (q : ℕ) (T : ValuationSubring (B F)) (s : T.decompositionSubgroup F) :=
  ∀ x : T, T.valuation ((s⁻¹).val x.val - x.val ^ q) < 1

theorem mempow (T : ValuationSubring (B F)) (x : B F) {n : ℕ} (hn : 0 < n) :
    x^n ∈ T ↔ x ∈ T := by
  rw [←T.valuation_le_one_iff,←T.valuation_le_one_iff,map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hn.ne'

theorem fm {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (e : L →ₐ[F] B F) (v : P F) (T U : ValuationSubring (B F))
    (hT : T.comap (algebraMap F (B F)) = v.val) (hU : U.comap (algebraMap F (B F)) = v.val) :
    ∃ g : G F, ∀ z : L, g (e z) ∈ U ↔ e z ∈ T := by
  letI : IsDiscreteValuationRing v.val := v.property
  letI : Algebra L (B F) := e.toAlgebra
  letI : IsScalarTower F L (B F) := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have base (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val) :
      (V.comap (algebraMap L (B F))).comap (algebraMap F L) = v.val := by
    rw [←hv]
    ext x
    change e (algebraMap F L x) ∈ V ↔ algebraMap F (B F) x ∈ V
    rw [e.commutes]
  obtain ⟨a,ha⟩ := (GeomCheb4.extend v.val _ (base T hT) _ (base U hU)).2
  obtain ⟨g,rfl⟩ := (AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=L) (B F)) a
  refine ⟨g,fun z => ?_⟩
  have eq := ha z
  change g (algebraMap L (B F) z) ∈ U ↔ _
  rw [←AlgEquiv.restrictNormal_commutes g L z]
  exact eq

theorem move (p : ℕ) [Fact p.Prime] [CharP F p] (v : P F)
    (T U : ValuationSubring (B F)) (hT : T.comap (algebraMap F (B F)) = v.val)
    (hU : U.comap (algebraMap F (B F)) = v.val) :
    ∃ a : G F, ∀ x, a x ∈ U ↔ x ∈ T := by
  classical
  letI : IsDiscreteValuationRing v.val := v.property
  letI := compact_aut F
  let A (x : B F) : Set (G F) := {a | a x ∈ U ↔ x ∈ T}
  have hc (x : B F) : IsClosed (A x) := by
    apply isClosed_of_closure_subset
    intro g hg
    obtain ⟨a,ha,he⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually (ev_agree g x)).exists
    change g x ∈ U ↔ x ∈ T
    rw [←he];exact ha
  let S := separableClosure F (B F)
  haveI : CharP S p := CharP.of_ringHom_of_ne_zero (algebraMap F S) p (Fact.out : p.Prime).ne_zero
  choose m y hy using fun x : B F => IsPurelyInseparable.pow_mem S p x
  have hf (s : Finset (B F)) : (⋂ x ∈ s, A x).Nonempty := by
    let R := s.image y
    let L := (FiniteGaloisIntermediateField.adjoin F (R:Set S)).toIntermediateField
    let e : L →ₐ[F] B F := S.val.comp L.val
    obtain ⟨g,ha⟩ := fm e v T U hT hU
    refine ⟨g,Set.mem_iInter₂.mpr fun x hx => ?_⟩
    let z : L := ⟨y x,FiniteGaloisIntermediateField.subset_adjoin F (R:Set S) (Finset.mem_image_of_mem y hx)⟩
    have hz : e z = x^(p^m x) := hy x
    have eq := ha z
    rw [hz,
      map_pow,mempow U _ (pow_pos (Fact.out : p.Prime).pos _),mempow T _ (pow_pos (Fact.out : p.Prime).pos _)] at eq
    exact eq
  obtain ⟨a,ha⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨a,Set.mem_iInter.mp ha⟩

theorem cg (s : G F) {x : B F} (hx : C p x) : C p (s x) := by
  obtain ⟨m,hm,h⟩ := hx
  exact ⟨m,hm,by rw [←map_pow,h]⟩

theorem dg (s : G F) (d : ℕ) :
    deg p s d ↔ ∀ x : B F, C p x → (s x)^(p^d) = x := by
  constructor
  · intro h x hx
    rw [← h _ (cg s hx)]
    exact s.symm_apply_apply x
  · intro h x hx
    have z := h _ (cg s⁻¹ hx)
    rw [show s (s⁻¹ x) = x from s.apply_symm_apply _] at z
    exact z.symm

theorem dprod {a b : G F} {i j : ℕ} (ha : deg p a i) (hb : deg p b j) : deg p (a*b) (i+j) := by
  intro x hx
  rw [mul_inv_rev,AlgEquiv.mul_apply,ha _ hx,map_pow,hb _ hx,←pow_mul,←pow_add,add_comm j i]

theorem dpow {s : G F} {d : ℕ} (hs : deg p s d) (n : ℕ) : deg p (s^n) (d*n) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact dprod ih hs

theorem ddiv {a b : G F} {i j : ℕ} (ha : deg p a (i+j)) (hb : deg p b j) :
    deg p (a*b⁻¹) i := by
  intro x hx
  rw [mul_inv_rev,inv_inv,AlgEquiv.mul_apply,ha _ hx,add_comm i j,pow_add,pow_mul,map_pow b,map_pow b,
    (dg b j).mp hb _ hx]

theorem dconj (a : G F) {b : G F} {i : ℕ} (hb : deg p b i) : deg p (a*b*a⁻¹) i := by
  intro x hx
  simp only [mul_inv_rev, inv_inv, AlgEquiv.mul_apply, hb _ (cg a⁻¹ hx), map_pow]
  rw [show a (a⁻¹ x) = x from a.apply_symm_apply _]

theorem den (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] : Dense {s : G F | ∃ n, deg p s n} := by
  have c := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
  have hq : Nat.card (ZMod p) = p := by simp [Nat.card_eq_fintype_card]
  rw [hq] at c
  obtain ⟨a,_,b⟩ := c
  choose d h hq T Q hd using a
  choose V hv using T
  choose f hf using fun v => Q v (V v) (hv v)
  apply (b ∅ 0 f (fun v => ⟨_,hv v,hf v⟩)).mono
  rintro s ⟨v,_,_,u,_,rfl⟩
  exact ⟨_,dconj u ((dg _ _).mpr (hd v _ ⟨_,hv v,hf v⟩))⟩

theorem stable {T : ValuationSubring (B F)} (s : T.decompositionSubgroup F) (x : B F) :
    s.val x ∈ T ↔ x ∈ T := by
  have hs : s.val⁻¹ • T = T := MulAction.mem_stabilizer_iff.mp (s⁻¹).property
  simpa [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem] using
    (show x ∈ s.val⁻¹ • T ↔ x ∈ T by rw [hs])

theorem normMove (dense : Dense {s : G F | ∃ n, deg p s n})
    (T : ValuationSubring (B F)) (s : T.decompositionSubgroup F) {d : ℕ}
    (hd : 0 < d) (hs : deg p s.val d) (a : G F) :
    ∃ t : G F, (∃ m : ℕ, m < d ∧ deg p t m) ∧ ∀ x, (a⁻¹*t) x ∈ T ↔ x ∈ T := by
  classical
  letI := compact_aut F
  let D := {s : G F | ∃ m : ℕ, m < d ∧ deg p s m}
  have hc : IsClosed D := by
    have eq : D = ⋃ m : Fin d, {s | deg p s m.val} := by
      ext u
      simp only [D, Set.mem_setOf_eq, Set.mem_iUnion]
      exact ⟨by rintro ⟨m,h,r⟩; exact ⟨⟨m,h⟩,r⟩,by rintro ⟨m,r⟩; exact ⟨_,m.isLt,r⟩⟩
    rw [eq]
    apply isClosed_iUnion_of_finite
    intro m
    apply isClosed_of_closure_subset
    intro z hz
    apply (dg _ _).mpr
    intro x hx
    obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually (ev_agree z x)).exists
    rw [←he]
    exact (dg y _).mp hy _ hx
  let A := (T.decompositionSubgroup F : Set (G F))
  let f : G F × G F → G F := fun x => x.1*x.2
  have cp : IsCompact (f '' (D ×ˢ A)) :=
    (hc.isCompact.prod (closed_decomp T).isCompact).image continuous_mul
  have inc : {s : G F | ∃ n, deg p s n} ⊆ f '' (D ×ˢ A) := by
    rintro g ⟨n,hg⟩
    rw [← Nat.mod_add_div n d] at hg
    refine ⟨(g * (s.val ^ (n/d))⁻¹, s.val ^ (n/d)),⟨⟨_,Nat.mod_lt n hd,ddiv hg (dpow hs _)⟩,
      (T.decompositionSubgroup F).pow_mem s.property _⟩,?_⟩
    simp [f]
  obtain ⟨⟨t,v⟩,⟨ht,hv⟩,he⟩ := closure_minimal inc cp.isClosed (dense a)
  refine ⟨t,ht,?_⟩
  change t*v = a at he
  rw [←he, mul_inv_rev, mul_assoc,inv_mul_cancel,mul_one]
  exact stable (⟨v,hv⟩ : T.decompositionSubgroup F)⁻¹

theorem dst (T : ValuationSubring (B F)) (s : G F) (hs : ∀ x, s x ∈ T ↔ x ∈ T) :
    s ∈ T.decompositionSubgroup F := by
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change s⁻¹ x ∈ T ↔ x ∈ T
  rw [← hs (s⁻¹ x), show s (s⁻¹ x) = x from s.apply_symm_apply x]

theorem fg {T : ValuationSubring (B F)} (s : T.decompositionSubgroup F) (q : ℕ) :
    fr q T s ↔ ∀ x ∈ T, T.valuation ((s.val x)^q - x) < 1 := by
  constructor
  · intro h x hx
    have he := h ⟨_,(stable s _).mpr hx⟩
    change T.valuation (s.val⁻¹ (s.val x) - (s.val x)^q) < 1 at he
    rw [show s.val⁻¹ (s.val x)=x from s.val.symm_apply_apply x,Valuation.map_sub_swap] at he
    exact he
  · intro h x
    have he := h _ ((stable s⁻¹ _).mpr x.property)
    change T.valuation ((s.val (s.val⁻¹ x.val)) ^ q - s.val⁻¹ x.val) < 1 at he
    rw [show s.val (s.val⁻¹ x.val) = x.val from s.val.apply_symm_apply _,Valuation.map_sub_swap] at he
    exact he

theorem imove {T U : ValuationSubring (B F)} {a : G F} (ha : ∀ x, a x ∈ U ↔ x ∈ T)
    {g : G F} (hg : g ∈ Iner F T) : a*g*a⁻¹ ∈ Iner F U := by
  apply (Exc4.inertia U _).mpr
  have e := (Exc4.inertia T _).mp hg
  obtain ⟨s,_,rfl⟩ := hg
  simpa using (GeomCheb4.transport T U a s.val 1 ha ⟨stable s,by simpa using e⟩).2

theorem ic {T U : ValuationSubring (B F)} {a : G F} (ha : ∀ x, a x ∈ U ↔ x ∈ T)
    (g : G F) : g ∈ Iner F T ↔ a*g*a⁻¹ ∈ Iner F U := by
  refine ⟨imove ha,fun h => ?_⟩
  have hi (x : B F) : a⁻¹ x ∈ T ↔ x ∈ U := by
    rw [←ha,show a (a⁻¹ x) = x from a.apply_symm_apply x]
  simpa [mul_assoc] using imove hi h

theorem ratio [Algebra (RatFunc (ZMod p)) F]
    {T U : ValuationSubring (B F)} {a : G F} (ha : ∀ x, a x ∈ U ↔ x ∈ T)
    {q d : ℕ} (hq : q = p^d) (g : T.decompositionSubgroup F) (hg : fr q T g)
    (h : U.decompositionSubgroup F) (hh : fr q U h) :
    h.val*(a*g.val*a⁻¹)⁻¹ ∈ Iner F U := by
  have t := GeomCheb4.transport T U a g.val q ha ⟨stable g,(fg g q).mp hg⟩
  have en : Nat.card (ZMod p)^d = q := by simp [Nat.card_eq_fintype_card,hq]
  have hd := GeomCheb4.uniqueAt (ZMod p) U h.val (a*g.val*a⁻¹) d
    (by rw [en];exact (fg h q).mp hh) (by rw [en];exact t.2)
  apply (Exc4.inertia U _).mpr
  intro x hx
  let u := a*g.val*a⁻¹
  have e : u (u⁻¹ x) = x := u.apply_symm_apply _
  have r := hd (u⁻¹ x) ((t.1 _).mp (e.symm ▸ hx))
  change U.valuation (h.val (u⁻¹ x) - u (u⁻¹ x)) < 1 at r
  rw [e] at r
  exact r

theorem wi {x : G F} (h : x ∈ W p F) : x⁻¹ ∈ W p F := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,by simpa using hd.symm⟩

theorem diffW {a b : G F} {i j : ℕ} (ha : deg p a i) (hb : deg p b j) :
    a*b⁻¹ ∈ W p F := by
  rcases le_total j i with hij|hij
  · rw [←Nat.sub_add_cancel hij] at ha
    exact ⟨_,Or.inl (ddiv ha hb)⟩
  rw [←Nat.sub_add_cancel hij] at hb
  exact ⟨_,Or.inr (by rw [mul_inv_rev,inv_inv];exact ddiv hb ha)⟩

theorem wm {x y : G F} (h : x ∈ W p F) (k : y ∈ W p F) : x*y ∈ W p F := by
  obtain ⟨i,hi|hi⟩ := h <;> obtain ⟨j,hj|hj⟩ := k
  · exact ⟨_,Or.inl (dprod hi hj)⟩
  · simpa using diffW hi hj
  · have hh : deg p (x*y*x⁻¹) j := dconj x hj
    simpa [mul_assoc] using diffW hh hi
  · exact ⟨_,Or.inr (by rw [mul_inv_rev];exact dprod hj hi)⟩

theorem gz {s : G F} : s∈geo p F ↔ deg p s 0 := by
  rw [dg]
  simp [geo]
theorem gw {s : G F} (h : s ∈ geo p F) : s ∈ W p F := ⟨0,Or.inl (gz.mp h)⟩

theorem ig [Algebra (RatFunc (ZMod p)) F] {T : ValuationSubring (B F)}
    {g : G F} (hg : g ∈ Iner F T) : g ∈ geo p F := by
  intro x hx
  have hq : Nat.card (ZMod p) = p := by simp [Nat.card_eq_fintype_card]
  simpa using GeomCheb4.degree (ZMod p) F T g 1 (by simpa using (Exc4.inertia T _).mp hg) x
    (by rw [hq];exact hx)

abbrev NC (U : Set (P F)) (V : P F → ValuationSubring (B F)) :=
  (Subgroup.normalClosure {g : G F | ∃ v∈U,g∈Iner F (V v)}).topologicalClosure

theorem ncIn (U : Set (P F)) (V : P F → ValuationSubring (B F)) {v : P F} (hv : v∈U)
    {T : ValuationSubring (B F)} {a : G F} (ha : ∀ x, a x ∈ T ↔ x ∈ V v) :
    Iner F T ≤ Subgroup.normalClosure {g : G F | ∃ v∈U,g∈Iner F (V v)} := by
  intro g hg
  have hi (x : B F) : a⁻¹ x ∈ V v ↔ x ∈ T := by
    rw [←ha,show a (a⁻¹ x) = x from a.apply_symm_apply x]
  have h : a⁻¹*g*(a⁻¹)⁻¹ ∈ Subgroup.normalClosure {g : G F | ∃ v∈U,g∈Iner F (V v)} :=
    Subgroup.subset_normalClosure ⟨v,hv,imove hi hg⟩
  simpa [mul_assoc] using Subgroup.Normal.conj_mem _ h a

theorem ncEq (p : ℕ) [Fact p.Prime] [CharP F p] (U : Set (P F))
    (V V' : P F → ValuationSubring (B F))
    (hv : ∀ v : P F,(V v).comap (algebraMap F (B F))=v.val)
    (hv' : ∀ v : P F,(V' v).comap (algebraMap F (B F))=v.val) :
    NC U V' ≤ NC U V := by
  apply Subgroup.topologicalClosure_mono
  apply Subgroup.normalClosure_le_normal
  rintro g ⟨v,h,hg⟩
  obtain ⟨a,ha⟩ := move p v _ _ (hv v) (hv' v)
  exact ncIn U V h ha hg

abbrev M (I k : Type) := Matrix I I k
variable {I k : Type} [Field k] [Fintype I] [DecidableEq I] {Γ : Type} [Group Γ]
def act (τ : Γ →* Equiv.Perm I) (g : Γ) : M I k ≃+* M I k :=
  Matrix.reindexRingEquiv k (τ g⁻¹)⁻¹

theorem ac (τ : Γ →* Equiv.Perm I) (g h : Γ) (x : M I k) :
    act τ (g*h) x = act τ g (act τ h x) := by
  ext i j
  change x (τ (g*h)⁻¹ i) (τ (g*h)⁻¹ j) = x (τ h⁻¹ (τ g⁻¹ i)) (τ h⁻¹ (τ g⁻¹ j))
  rw [mul_inv_rev,map_mul];rfl

theorem ae {τ : Γ →* Equiv.Perm I} {g h : Γ} (e : τ g = τ h) (x : M I k) :
    act τ g x = act τ h x := by unfold act;rw [map_inv,map_inv,e]

theorem ai {τ : Γ →* Equiv.Perm I} {g : Γ} (e : τ g = 1) (x : M I k) :
    act τ g x = x := by unfold act;rw [map_inv,e,inv_one,inv_one];rfl

variable {L : Subgroup (M I k)ˣ}
theorem lv {x y : L} (h : x.val.val = y.val.val) : x = y := Subtype.ext (Units.ext h)

theorem ker [Algebra (RatFunc (ZMod p)) F] [TopologicalSpace k] [T2Space k]
    (dense : Dense {s : G F | ∃ n, deg p s n})
    (V : P F → ValuationSubring (B F)) (U : Set (P F))
    (τ : G F →* Equiv.Perm I) (ρ : G F → L) (op : IsOpen (τ.ker : Set (G F)))
    (mul : ∀ g∈W p F, ∀ h∈W p F, (ρ (g*h)).val.val = (ρ g).val.val * act τ g (ρ h).val.val)
    (co : ∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) (geo p F))
    (hu : ∀ v∈U, ∀ g∈(V v).inertiaSubgroup F, τ g.val = 1 ∧ ρ g.val = 1) :
    ∀ g ∈ NC U V, g ∈ geo p F ∧ τ g = 1 ∧ ρ g = 1 := by
  classical
  have go : (1 : G F) ∈ geo p F := fun _ _ => rfl
  have ro : ρ 1 = 1 := by
    have e := mul 1 (gw go) 1 (gw go)
    rw [one_mul,ai (map_one τ)] at e
    have he : ρ 1 = ρ 1 * ρ 1 := lv e
    exact (mul_left_cancel ((mul_one (ρ 1)).trans he)).symm
  let Z : Subgroup (G F) :=
    { carrier := {g | g ∈ geo p F ∧ τ g = 1 ∧ ρ g = 1}
      one_mem' := ⟨go,map_one τ,ro⟩
      mul_mem' := by
        rintro x y ⟨a,b,c⟩ ⟨d,e,f⟩
        refine ⟨fun z hz => by rw [AlgEquiv.mul_apply,d _ hz,a _ hz],by rw [map_mul,b,e,one_mul],lv ?_⟩
        rw [mul x (gw a) y (gw d),c,f]
        simp
      inv_mem' := by
        rintro x ⟨a,b,c⟩
        have h : x⁻¹ ∈ geo p F := fun z hz => x.symm_apply_eq.mpr (a z hz).symm
        refine ⟨h,by rw [map_inv,b,inv_one],lv ?_⟩
        have e := mul x (gw a) x⁻¹ (gw h)
        rw [mul_inv_cancel,ro,c,ai b,Subgroup.coe_one,Units.val_one,one_mul] at e
        exact e.symm }
  have gc : IsClosed (geo p F) := by
    apply isClosed_of_closure_subset
    intro g hg x hx
    obtain ⟨s,hs,he⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually (ev_agree g x)).exists
    exact he.symm.trans (hs x hx)
  have zc : IsClosed (Z : Set (G F)) := by
    apply isClosed_of_closure_subset
    intro g hg
    refine ⟨closure_minimal (fun x (h : x ∈ Z) => h.1) gc hg,
      closure_minimal (show (Z : Set (G F)) ⊆ τ.ker from fun _ h => h.2.1)
        (τ.ker.isClosed_of_isOpen op) hg,lv ?_⟩
    ext i j
    exact (closure_minimal (show (Z : Set (G F)) ⊆ {s | s ∈ geo p F ∧
      (ρ s).val.val i j = (1 : L).val.val i j} from fun x h => ⟨h.1,by rw [h.2.2]⟩)
        (gc.isClosed_eq (co i j) continuousOn_const) hg).2
  haveI : Z.Normal := by
    constructor
    rintro x ⟨a,b,c⟩ g
    have cs : IsClosed {u : G F | u*x*u⁻¹ ∈ Z} :=
      zc.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
    apply closure_minimal _ cs (dense g)
    rintro u ⟨m,hm⟩
    have hw : u ∈ W p F := ⟨_,Or.inl hm⟩
    refine ⟨gz.mpr (dconj _ (gz.mp a)),by rw [map_mul,map_mul,b,mul_one,map_inv,mul_inv_cancel],lv ?_⟩
    have he := mul u hw u⁻¹ (wi hw)
    rw [mul_inv_cancel,ro] at he
    rw [mul _ (wm hw (gw a)) _ (wi hw),mul _ hw _ (gw a),c,
      ae (show τ (u*x) = τ u by rw [map_mul,b,mul_one]),Subgroup.coe_one,Units.val_one,map_one,mul_one]
    exact he.symm
  have h : NC U V ≤ Z := by
    apply Subgroup.topologicalClosure_minimal _ _ zc
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨v,hv,t,ht,rfl⟩
    exact ⟨ig (T:=V v) ⟨t,ht,rfl⟩,hu v hv t ht⟩
  exact fun _ hg => h hg

variable {J : Type} [Fintype J]
def tor (u : I → J → ℤ) (z : J → kˣ) : M I k :=
  Matrix.diagonal fun i => (∏ j, z j ^ u i j).val

theorem ti (u : I → J → ℤ)
    (sp : ∀ a : J → ℤ, ∃ e : I → ℤ, ∀ j, a j = ∑ i,e i * u i j) :
    Function.Injective (tor (k:=k) u) := by
  classical
  intro z y he
  have e (i : I) : (∏ j, z j ^ u i j) = ∏ j, y j ^ u i j :=
    Units.ext (congrFun (Matrix.diagonal_injective he) i)
  have sz (a : kˣ) (b : I → ℤ) (s : Finset I) : a^(∑ i∈s,b i) = ∏ i∈s,a^(b i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add,ih]
  funext j
  obtain ⟨m,hm⟩ := sp (fun l => if j=l then 1 else 0)
  have ex (x : J → kˣ) : x j = ∏ i,(∏ l, x l ^ u i l)^m i := by
    simp only [←Finset.prod_zpow,←zpow_mul]
    rw [Finset.prod_comm]
    simp_rw [←sz,mul_comm (u _ _),←hm]
    simp
  rw [ex z,ex y]
  exact Finset.prod_congr rfl fun i _ => by rw [e i]

theorem tp (τ : Γ →* Equiv.Perm I)
    (hl : ∀ g : Γ, ∀ x∈L, ∃ y∈L, y.val = act τ g x.val)
    (u : I → J → ℤ)
    (ht : ∀ z, ∃ x∈L, x.val = tor u z)
    (hc : ∀ x∈L, (∀ z,Commute x.val (tor u z)) → ∃ z,x.val = tor u z)
    (t : Γ) (z : J → kˣ) : ∃ z', tor u z' = act τ t (tor u z) := by
  obtain ⟨x,hx,he⟩ := ht z
  obtain ⟨y,hy,ye⟩ := hl t x hx
  rw [he] at ye
  suffices ∀ z, Commute y.val (tor u z) by
    obtain ⟨z',e⟩ := hc y hy this
    exact ⟨z',e.symm.trans ye⟩
  intro w
  rw [ye]
  change Commute ((tor u z).submatrix (τ t⁻¹) (τ t⁻¹)) (tor u w)
  unfold tor
  rw [Matrix.submatrix_diagonal_equiv]
  unfold Commute SemiconjBy
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1;funext i; exact mul_comm _ _

def jj (n : ℕ) (τ : Γ →* Equiv.Perm I) (g : Γ) (x : L) (z b s : M I k) :=
  (∃ a : L,s = a.val.val * z * act τ g a.val.inv) ∧
  (∃ y : L,b=y.val.val) ∧ (b-1)^n=0 ∧
  b*s=s*act τ g b ∧ x.val.val=b*s

theorem push (n : ℕ) (τ : Γ →* Equiv.Perm I)
    (hl : ∀ g : Γ, ∀ x∈L, ∃ y∈L, y.val = act τ g x.val)
    {g h t : Γ} (e : τ h * τ t = τ t * τ g)
    {x y : L} (a : L) (r : y.val.val = a.val.val * act τ t x.val.val * act τ h a.val.inv)
    {z z' b s : M I k} (hz : z' = act τ t z) (j : jj n τ g x z b s) :
    jj n τ h y z' (a.val.val * act τ t b * a.val.inv)
      (a.val.val * act τ t s * act τ h a.val.inv) := by
  have eh (v : M I k) : act τ h (act τ t v) = act τ t (act τ g v) := by
    rw [←ac,←ac];apply ae;rw [map_mul,map_mul,e]
  have lift (l : L) : ∃ m : L, m.val.val = act τ t l.val.val ∧ m.val.inv = act τ t l.val.inv := by
    obtain ⟨m,hm,hh⟩ := hl t _ l.property
    refine ⟨⟨m,hm⟩,hh,?_⟩
    change m.inv = _
    have a : m.val * act τ t l.val.inv = 1 := by rw [hh,←map_mul,l.val.val_inv,map_one]
    rw [←mul_one m.inv,←a,←mul_assoc,m.inv_val,one_mul]
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩,hn,hc,he⟩ := j
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨m,hv',hvi⟩ := lift v
    refine ⟨a*m,?_⟩
    change _ = a.val.val * m.val.val * z' * act τ h (m.val.inv * a.val.inv)
    rw [hv,hv',hvi,hz,map_mul,map_mul,map_mul,←eh]
    simp only [mul_assoc]
  · obtain ⟨m,hm,_⟩ := lift u
    exact ⟨a*m*a⁻¹,by rw [hu,←hm];rfl⟩
  · have co : a.val.val * act τ t b * a.val.inv - 1 =
        a.val.val * act τ t (b-1) * (↑(a.val⁻¹) : M I k) := by
      rw [map_sub,map_one,mul_sub,mul_one,sub_mul,Units.mul_inv]
      rfl
    rw [co,Units.conj_pow,←map_pow,hn,map_zero,mul_zero,zero_mul]
  · have h0 : a.val.inv * a.val.val = 1 := a.val.inv_val
    have h1 : act τ h a.val.inv * act τ h a.val.val = 1 := by rw [←map_mul,h0,map_one]
    have bb := congrArg (act τ t) hc
    rw [map_mul,map_mul,←eh] at bb
    rw [map_mul,map_mul]
    simp only [mul_assoc,← mul_assoc a.val.inv a.val.val,h0,one_mul,
      ←mul_assoc (act τ h a.val.inv) (act τ h a.val.val),h1,←mul_assoc (act τ t b) (act τ t s),bb]
  · rw [r,he,map_mul]
    simp only [mul_assoc,←mul_assoc a.val.inv a.val.val,a.val.inv_val,one_mul]

theorem trans (τ : G F →* Equiv.Perm I) (ρ : G F → L)
    (mul : ∀ g∈W p F,∀ h∈W p F,(ρ (g*h)).val.val=(ρ g).val.val * act τ g (ρ h).val.val)
    {t g h : G F} (ht : t ∈ W p F) (hg : g ∈ W p F) (hh : h ∈ W p F)
    (r : (h*(t*g*t⁻¹)⁻¹) ∈ geo p F ∧ τ (h*(t*g*t⁻¹)⁻¹) = 1 ∧ ρ (h*(t*g*t⁻¹)⁻¹) = 1) :
    τ h * τ t = τ t * τ g ∧
    (ρ h).val.val = (ρ t).val.val * act τ t (ρ g).val.val * act τ h (ρ t).val.inv := by
  let x := h*(t*g*t⁻¹)⁻¹
  have e : h*t = x*(t*g) := by unfold x;group
  constructor
  · rw [←map_mul,e,map_mul,show τ x = 1 from r.2.1,one_mul,map_mul]
  have hx := mul x (gw r.1) (t*g) (wm ht hg)
  rw [←e,mul _ hh _ ht,mul _ ht _ hg,ai (show τ x = 1 from r.2.1),show ρ x = 1 from r.2.2,
    Subgroup.coe_one,Units.val_one,one_mul] at hx
  rw [←hx,mul_assoc,←map_mul,(ρ t).val.val_inv,map_one,mul_one]

theorem existsDen [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : P F) (T : ValuationSubring (B F)) (ht : T.comap (algebraMap F (B F)) = v.val) :
    let q := Nat.card (IsLocalRing.ResidueField v.val)
    ∃ d : ℕ, 0 < d ∧ q = p^d ∧
      ∀ U : ValuationSubring (B F), U.comap (algebraMap F (B F)) = v.val →
        (∃ h,fr q U h) ∧ (∀ h,fr q U h → h.val∈W p F ∧ deg p h.val d) := by
  intro q
  have h := GeomCheb4.first (ZMod p) F v
  rw [show Nat.card (ZMod p) = p by simp [Nat.card_eq_fintype_card]] at h
  obtain ⟨d,hd,hq,_,ex,e⟩ := h
  refine ⟨d,hd,hq,fun U hu => ?_⟩
  obtain ⟨g,hs,hg⟩ := ex U hu
  refine ⟨⟨⟨g,dst U g hs⟩,(fg _ _).mpr hg⟩,fun a ha => ?_⟩
  have dc := (dg a.val d).mpr (e a.val ⟨U,hu,stable a,(fg a q).mp ha⟩)
  exact ⟨⟨_,Or.inl dc⟩,dc⟩

theorem pick [CharP F p] (dense : Dense {s : G F | ∃ n,deg p s n})
    (v : P F) (T : ValuationSubring (B F)) (ht : T.comap (algebraMap F (B F)) = v.val)
    {d : ℕ} (hd : 0 < d) (s : T.decompositionSubgroup F) (hs : deg p s.val d) :
    ∃ f : ValuationSubring (B F) → G F, f T = 1 ∧
      ∀ U : ValuationSubring (B F), U.comap (algebraMap F (B F)) = v.val →
      (∃ m : ℕ, m < d ∧ deg p (f U) m) ∧ (∀ x, f U x ∈ U ↔ x ∈ T) := by
  classical
  have ex (U : ValuationSubring (B F)) : ∃ t : G F, (U = T → t = 1) ∧
      (U.comap (algebraMap F (B F)) = v.val →
      (∃ m : ℕ, m < d ∧ deg p t m) ∧ (∀ x, t x ∈ U ↔ x ∈ T)) := by
    by_cases h : U=T
    · subst U
      exact ⟨1,fun _ => rfl,fun _ => ⟨⟨0,hd,fun _ _ => by simp⟩,fun _ => Iff.rfl⟩⟩
    by_cases hu : U.comap (algebraMap F (B F))=v.val
    · obtain ⟨a,ha⟩ := move p v T U ht hu
      obtain ⟨t,hm,hj⟩ := normMove dense T s hd hs a
      refine ⟨t,fun e => (h e).elim,fun _ => ⟨hm,fun x => ?_⟩⟩
      have hh := hj x
      rw [←ha,AlgEquiv.mul_apply,show a (a⁻¹ (t x)) = t x from a.apply_symm_apply _] at hh
      exact hh
    exact ⟨1,fun _ => rfl,fun e => (hu e).elim⟩
  choose f a b using ex
  exact ⟨f,a T rfl,b⟩
end
end InTf
open InTf
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4WeilInertiaTwistedFrobeniusTransport : (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [Field k] [TopologicalSpace k] [T2Space k],
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let above := fun (v : P) (T : ValuationSubring B) =>
      T.comap (algebraMap F B) = v.val
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x, c x → g x = x}
    let deg := fun (g : Γ) (d : ℕ) => ∀ x, c x → (g⁻¹) x = x ^ (p ^ d)
    let W := {g : Γ | ∃ d, deg g d ∨ deg g⁻¹ d}
    let fr := fun (v : P) (T : ValuationSubring B) (g : T.decompositionSubgroup F) =>
      ∀ x : T, T.valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
    let inertia := fun T : ValuationSubring B =>
      (T.inertiaSubgroup F).map (T.decompositionSubgroup F).subtype
    let I := Fin n
    let J := Fin r
    let M := Matrix I I k
    ∀ (V : P → ValuationSubring B) (U : Set P) (τ : Γ →* Equiv.Perm I)
      (L : Subgroup Mˣ) (u : I → J → ℤ) (ρ : Γ → L),
    let act := fun (g : Γ) (x : M) => Matrix.of fun i j => x (τ g⁻¹ i) (τ g⁻¹ j)
    let tor := fun z : J → kˣ =>
      Matrix.diagonal fun i : I => (∏ j, z j ^ u i j).val
    let jordan := fun (g : Γ) (z : J → kˣ) (b s : M) =>
      (∃ a : L, s = a.val.val * tor z * act g a.val.inv) ∧
      (∃ y : L, b = y.val.val) ∧ (b-1)^n = 0 ∧
      b*s = s*act g b ∧ (ρ g).val.val = b*s
    let sat := fun g z => ∃ b s, jordan g z b s
    let N := (Subgroup.normalClosure {g : Γ | ∃ v∈U, g∈inertia (V v)}).topologicalClosure
    let unram := fun T : ValuationSubring B =>
      ∀ g∈T.inertiaSubgroup F, τ g.val = 1 ∧ ρ g.val = 1
    (∀ v, above v (V v)) → IsOpen (τ.ker : Set Γ) →
    (∀ g : Γ, ∀ x∈L, ∃ y∈L, y.val = act g x.val) →
    (∀ a : J → ℤ, ∃ e : I → ℤ, ∀ j, a j = ∑ i, e i * u i j) →
    (∀ z, ∃ x∈L, x.val = tor z) →
    (∀ x∈L, (∀ z, Commute x.val (tor z)) → ∃ z, x.val = tor z) →
    (∀ g∈W, ∀ h∈W, (ρ (g*h)).val.val = (ρ g).val.val * act g (ρ h).val.val) →
    (∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) geom) →
    (∀ v∈U, unram (V v)) →
    ((N : Set Γ) ⊆ geom ∧ N ≤ τ.ker ∧ (∀ g∈N, ρ g = 1) ∧
      (∀ g h : Γ, g∈W → g⁻¹*h∈N → h∈W ∧ τ g = τ h ∧ ρ g = ρ h)) ∧
    (∀ V' : P → ValuationSubring B, (∀ v, above v (V' v)) →
      (Subgroup.normalClosure {g : Γ | ∃ v∈U, g∈inertia (V' v)}).topologicalClosure = N) ∧
    ∃ (d : P → ℕ) (φ : ∀ v, (V v).decompositionSubgroup F)
      (a : P → ValuationSubring B → Γ),
      ∀ v : P, 0 < d v ∧ q v = p ^ d v ∧ fr v (V v) (φ v) ∧ a v (V v) = 1 ∧
      ∀ T : ValuationSubring B, above v T →
        let t := a v T
        t∈W ∧ (∃ m : ℕ, m < d v ∧ deg t m) ∧
        (∀ x : B, t x∈T ↔ x∈V v) ∧
        (∀ g : Γ, g∈inertia (V v) ↔ t*g*t⁻¹∈inertia T) ∧
        (∃ h, fr v T h) ∧ (∀ h, fr v T h → h.val∈W ∧ deg h.val (d v)) ∧
        (v∈U → inertia T ≤ N ∧ unram T ∧
          ∀ g, fr v (V v) g → ∀ h, fr v T h →
            h.val*(t*g.val*t⁻¹)⁻¹∈inertia T ∧
            τ h.val = τ t * τ g.val * (τ t)⁻¹ ∧
            (ρ h.val).val.val = (ρ t).val.val * act t (ρ g.val).val.val *
              act h.val (ρ t).val.inv ∧
            ∀ z : J → kˣ, ∃! z' : J → kˣ,
              tor z' = act t (tor z) ∧
              (sat g.val z ↔ sat h.val z') ∧
              ∀ b s, jordan g.val z b s →
                jordan h.val z'
                  ((ρ t).val.val * act t b * (ρ t).val.inv)
                  ((ρ t).val.val * act t s * act h.val (ρ t).val.inv))) := by
  classical
  intro p n r hp F k ff af fn fk tk t2 B Γ P q above c geom deg W fr inertia I J M V U τ L u ρ act tor
    jordan sat N unram hv hop hl sp ht hc mul co hu
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero
    ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))) p hp.out.ne_zero
  have dense := InTf.den p F
  have kne := InTf.ker dense V U τ ρ hop mul co hu
  refine ⟨⟨fun _ h => (kne _ h).1,fun _ h => (kne _ h).2.1,fun _ h => (kne _ h).2.2,?_⟩,
    fun V' hv' => le_antisymm (ncEq p U V V' hv hv') (ncEq p U V' V hv' hv),?_⟩
  · intro g h hg he
    obtain ⟨a,b,c'⟩ := kne _ he
    have hw := gw a
    refine ⟨by have hh := wm hg hw;rw [mul_inv_cancel_left] at hh;exact hh,?_,InTf.lv ?_⟩
    · have e := congrArg (fun x => τ g*x) b
      simp [map_mul] at e
      exact e.symm
    have e := mul g hg _ hw
    rw [mul_inv_cancel_left,c'] at e
    change (ρ h).val.val = (ρ g).val.val * InTf.act τ g (1 : M) at e
    rw [map_one,mul_one] at e
    exact e.symm
  choose d hd hq vals using fun v => InTf.existsDen (p:=p) v (V v) (hv v)
  choose φ hφ using fun v => (vals v (V v) (hv v)).1
  choose a a1 ap using fun v => InTf.pick dense v (V v) (hv v) (hd v) (φ v)
    ((vals v (V v) (hv v)).2 _ (hφ v)).2
  refine ⟨d,φ,a,fun v => ⟨hd v,hq v,hφ v,a1 v,?_⟩⟩
  intro T hT t
  obtain ⟨em,ha⟩ := ap v T hT
  have wt : t∈W := ⟨_,Or.inl em.choose_spec.2⟩
  have valT := vals v T hT
  refine ⟨wt,em,ha,ic ha,valT.1,valT.2,?_⟩
  intro hvu
  have hin : inertia T ≤ N :=
    (ncIn U V hvu ha).trans (Subgroup.le_topologicalClosure _)
  refine ⟨hin,fun g hg => (kne _ (hin ⟨g,hg,rfl⟩)).2,?_⟩
  intro g hg h hh
  have wg := ((vals v (V v) (hv v)).2 _ hg).1
  have wh := (valT.2 _ hh).1
  have h1 := ratio ha (hq v) g hg h hh
  obtain ⟨e,m⟩ := InTf.trans τ ρ mul wt wg wh (kne _ (hin h1))
  refine ⟨h1,by rw [←e,mul_assoc,mul_inv_cancel,mul_one],m,?_⟩
  intro z
  obtain ⟨z',hz⟩ := InTf.tp τ hl u ht hc t z
  have push1 {b s : M} (hj : jordan g.val z b s) := InTf.push n τ hl e (ρ t) m hz hj
  refine ⟨z',⟨hz,⟨?_,?_⟩,fun b s j => push1 j⟩,fun w e => InTf.ti u sp (e.1.trans hz.symm)⟩
  · rintro ⟨b,s,j⟩
    exact ⟨_,_,push1 j⟩
  rintro ⟨b,s,j⟩
  have hi (x : B) : t⁻¹ x ∈ V v ↔ x ∈ T := by
    change t⁻¹ x ∈ V v ↔ _
    rw [←ha,show a v T (t⁻¹ x) = x from t.apply_symm_apply _]
  have h2 := ratio hi (hq v) h hh g hg
  have h2' : g.val*(t⁻¹*h.val*(t⁻¹)⁻¹)⁻¹ ∈ N :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨v,hvu,h2⟩)
  obtain ⟨e',m'⟩ := InTf.trans τ ρ mul (wi wt) wh wg (kne _ h2')
  have hz' : InTf.tor u z = InTf.act τ t⁻¹ (InTf.tor u z') := by
    rw [hz,←ac,inv_mul_cancel,ai (map_one _)]
  exact ⟨_,_,InTf.push n τ hl e' (ρ t⁻¹) m' hz' j⟩
