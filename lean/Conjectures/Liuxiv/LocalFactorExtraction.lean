import Conjectures.Liuxiv.RestrictedProductFixedVectors

noncomputable section
namespace Liuxiv.LocalFactorExtraction
open RestrictedProductFixedVectors

section General
variable {A G E V : Type*} [Group A] [Group G] [Field E] [AddCommGroup V] [Module E V]
  (ρ : Representation E A V) (e : G →* A) (r : Representation E G V) (K : Subgroup G)

def invariants : Submodule E V := Representation.invariants (r.comp K.subtype)

def stable (M : Submodule E V) : Prop := ∀ g : G, ∀ x ∈ M, r g x ∈ M

theorem stable_sup {M N : Submodule E V} (hm : stable r M) (hn : stable r N) :
    stable r (M ⊔ N) := by
  intro g x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, hm g y hy, _, hn g z hz, rfl⟩

def invisible (M : Submodule E V) : Prop :=
  stable r M ∧ ∀ x ∈ M, x ∈ invariants r K → x = 0

section Compact
variable [TopologicalSpace G] (hr : smooth r) (hc : IsCompact (K : Set G))

include hr hc in
theorem orbit_sum (x : V) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ y ∈ S, ∃ g ∈ K, r g x = y) ∧
      (∑ y ∈ S, y) ∈ invariants r K := by
  classical
  let S := (finite_orbit r hr K hc x).toFinset
  have mem (y : V) : y ∈ S ↔ ∃ g ∈ K, r g x = y := Set.Finite.mem_toFinset _
  have act (g : G) (hg : g ∈ K) (y : V) (hy : y ∈ S) : r g y ∈ S := by
    obtain ⟨a, ha, rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨g * a, K.mul_mem hg ha, by rw [map_mul]; rfl⟩
  refine ⟨S, ⟨_, (mem _).mpr ⟨1, K.one_mem, rfl⟩⟩, fun y => (mem y).mp, ?_⟩
  change ∀ g : K, r g.val (∑ y ∈ S, y) = ∑ y ∈ S, y
  rintro ⟨g, hg⟩
  rw [map_sum]
  refine Finset.sum_bij (fun y _ => r g y) (act g hg) ?_ ?_ (fun _ _ => rfl)
  · intro y _ z _ he
    have eq := congrArg (r g⁻¹) he
    simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] using eq
  · intro y hy
    exact ⟨r g⁻¹ y, act _ (K.inv_mem hg) y hy,
      by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩

variable [CharZero E]

include hr hc in
theorem invisible_sup {M N : Submodule E V} (hM : invisible r K M) (hN : invisible r K N) :
    invisible r K (M ⊔ N) := by
  refine ⟨stable_sup r hM.1 hN.1, ?_⟩
  intro x hx hfix
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨S, hS, horb, hsum⟩ := orbit_sum r K hr hc y
  have hzero : (∑ w ∈ S, w) = 0 := by
    refine hM.2 _ (M.sum_mem ?_) hsum
    intro w hw
    obtain ⟨g, _, rfl⟩ := horb w hw
    exact hM.1 g y hy
  have hNsum : (∑ w ∈ S, (x - w)) ∈ N := by
    apply N.sum_mem
    intro w hw
    obtain ⟨g, hg, rfl⟩ := horb w hw
    have hfx : r g x = x := (show ∀ a : K, r a.val x = x from hfix) ⟨g, hg⟩
    have hxy : r g y + r g z = x := by rw [← map_add, he, hfx]
    rw [← hxy, add_sub_cancel_left]
    exact hN.1 g z hz
  rw [Finset.sum_sub_distrib, Finset.sum_const, hzero, sub_zero,
    ← Nat.cast_smul_eq_nsmul E] at hNsum
  have hc0 := hN.2 _ hNsum ((invariants r K).smul_mem _ hfix)
  by_contra hne
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne') hne) hc0
end Compact

def splits : Prop :=
  ∀ a, ∃ (b : A) (g : G), a = b * e g ∧ ∀ t, Commute b (e t)

theorem move {M : Submodule E V} (hM : invisible (ρ.comp e) K M)
    (b : A) (hb : ∀ t, Commute b (e t)) :
    invisible (ρ.comp e) K (M.map (ρ b)) := by
  have comm (g : G) (x : V) :
      ρ b ((ρ.comp e) g x) = (ρ.comp e) g (ρ b x) := by
    change ρ b (ρ (e g) x) = ρ (e g) (ρ b x)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      (hb g).eq]
  constructor
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_, hM.1 g x hx, comm g x⟩
  · rintro _ ⟨x,hx,rfl⟩ hfix
    have hi : Function.Injective (ρ b) := by
      apply Function.LeftInverse.injective (g := ρ b⁻¹)
      intro t
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have hxi : x ∈ invariants (ρ.comp e) K := by
      intro g
      apply hi
      exact (comm g.val x).trans (hfix g)
    rw [hM.2 x hx hxi, map_zero]

variable [TopologicalSpace G] [CharZero E]
  (hs : splits e) (hr : smooth (ρ.comp e)) (hc : IsCompact (K : Set G))

include hs hr hc in
theorem detects [ρ.IsIrreducible] (hf : fixed (ρ.comp e) K)
    (M : Submodule E V) (hm : stable (ρ.comp e) M) (hn : M ≠ ⊥) :
    ∃ x ∈ M, x ∈ invariants (ρ.comp e) K ∧ x ≠ 0 := by
  classical
  by_contra! hz
  have hv : invisible (ρ.comp e) K M := ⟨hm, hz⟩
  obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff M).mp hn
  obtain ⟨y, hy, hfix⟩ := hf
  have hspan : y ∈ Submodule.span E (Set.range fun a => ρ a x) := by
    rw [cyclic ρ x hne]
    exact Submodule.mem_top
  have hall : ∃ N : Submodule E V, invisible (ρ.comp e) K N ∧ y ∈ N := by
    refine Submodule.span_induction
      (p := fun z _ => ∃ N : Submodule E V, invisible (ρ.comp e) K N ∧ z ∈ N)
      ?_ ⟨M,hv,M.zero_mem⟩ ?_ ?_ hspan
    · rintro _ ⟨a, rfl⟩
      obtain ⟨b,g,rfl,hb⟩ := hs a
      exact ⟨_, move ρ e K hv b hb, _, hm g x hx, by dsimp only; rw [map_mul]; rfl⟩
    · rintro u v _ _ ⟨L,hL,hu⟩ ⟨N,hN,hv'⟩
      exact ⟨_, invisible_sup (ρ.comp e) K hr hc hL hN,
        Submodule.mem_sup.mpr ⟨u,hu,v,hv',rfl⟩⟩
    · rintro c u _ ⟨N,hN,hu⟩
      exact ⟨N,hN,N.smul_mem c hu⟩
  obtain ⟨N,hN,hyN⟩ := hall
  exact hy (hN.2 y hyN fun k => hfix k.val k.property)

def simple (M : Submodule E V) : Prop :=
  stable r M ∧ M ≠ ⊥ ∧ ∀ N : Submodule E V, stable r N → N ≤ M → N ≠ ⊥ → M ≤ N

omit [CharZero E] [TopologicalSpace G] in
theorem simple_inside (U : Submodule E V) (hU : stable r U) (hne : U ≠ ⊥)
    (hd : FiniteDimensional E (U ⊓ invariants r K : Submodule E V))
    (hdet : ∀ M : Submodule E V, stable r M → M ≠ ⊥ →
      ∃ x ∈ M, x ∈ invariants r K ∧ x ≠ 0) :
    ∃ M ≤ U, simple r M := by
  classical
  let F := invariants r K
  let p := fun n : ℕ => ∃ D : Submodule E V, D ≤ U ∧ stable r D ∧ D ≠ ⊥ ∧
    Module.finrank E (D ⊓ F : Submodule E V) = n
  have hp : ∃ n, p n := ⟨_, U, le_rfl, hU, hne, rfl⟩
  obtain ⟨D, hDU, hD, hdne, hdim⟩ := Nat.find_spec hp
  have hDF : D ⊓ F ≤ U ⊓ F := inf_le_inf_right _ hDU
  have : FiniteDimensional E (D ⊓ F : Submodule E V) :=
    Submodule.finiteDimensional_of_le hDF
  obtain ⟨x, hx, hfix, hxne⟩ := hdet D hD hdne
  let M := Submodule.span E (Set.range fun g => r g x)
  have hMD : M ≤ D := Submodule.span_le.mpr (by
    rintro _ ⟨g, rfl⟩
    exact hD g x hx)
  have hxm : x ∈ M := Submodule.subset_span (Set.mem_range.mpr ⟨1, by rw [map_one]; rfl⟩)
  refine ⟨M, hMD.trans hDU, ?_, (Submodule.ne_bot_iff M).mpr ⟨x, hxm, hxne⟩, ?_⟩
  · intro g y hy
    refine (show M ≤ M.comap (r g) from Submodule.span_le.mpr ?_) hy
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨g * a, by dsimp only; rw [map_mul]; rfl⟩
  · intro N hN hNM hNne
    have hND := hNM.trans hMD
    have hl : Module.finrank E (D ⊓ F : Submodule E V) ≤
        Module.finrank E (N ⊓ F : Submodule E V) := by
      rw [hdim]
      exact Nat.find_min' hp ⟨N, hND.trans hDU, hN, hNne, rfl⟩
    have he : N ⊓ F = D ⊓ F :=
      Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ hND) hl
    have hxn : x ∈ N ⊓ F := he.symm ▸ (show x ∈ D ⊓ F from ⟨hx, hfix⟩)
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact hN g x hxn.1

omit [CharZero E] [TopologicalSpace G] in
theorem maximal_disjoint (M : Submodule E V) :
    ∃ N : Submodule E V, stable r N ∧ Disjoint M N ∧
      ∀ P, stable r P → Disjoint M P → N ≤ P → P ≤ N := by
  let S := {N : Submodule E V | stable r N ∧ Disjoint M N}
  have hb : (⊥ : Submodule E V) ∈ S := by
    refine ⟨?_, disjoint_bot_right⟩
    intro g x hx
    rw [(Submodule.mem_bot E).mp hx, map_zero]
    exact Submodule.zero_mem _
  have hu : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ T ∈ S, ∀ z ∈ c, z ≤ T := by
    intro c hc hch y hy
    have hmem := fun x : V => Submodule.mem_sSup_of_directed
      (z := x) (show c.Nonempty from ⟨y, hy⟩) hch.directedOn
    refine ⟨sSup c, ⟨?_, Submodule.disjoint_def.mpr ?_⟩, fun _ hz => le_sSup hz⟩
    · intro g x hx
      obtain ⟨P, hp, hxp⟩ := (hmem x).mp hx
      exact (hmem _).mpr ⟨P, hp, (hc hp).1 g x hxp⟩
    · intro x hxm hx
      obtain ⟨P, hp, hxp⟩ := (hmem x).mp hx
      exact Submodule.disjoint_def.mp (hc hp).2 x hxm hxp
  obtain ⟨N, _, hn, hmax⟩ := zorn_le_nonempty₀ S hu ⊥ hb
  exact ⟨N, hn.1, hn.2, fun _ hs hd hl => hmax ⟨hs, hd⟩ hl⟩

omit [CharZero E] [TopologicalSpace G] in
include hs in
theorem complement [ρ.IsIrreducible] (M : Submodule E V) (hM : simple (ρ.comp e) M) :
    ∃ N : Submodule E V, stable (ρ.comp e) N ∧ IsCompl M N := by
  obtain ⟨N, hN, hd, hmax⟩ := maximal_disjoint (ρ.comp e) M
  refine ⟨N, hN, hd, codisjoint_iff.mpr (top_unique ?_)⟩
  obtain ⟨x, hxm, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM.2.1
  rw [← cyclic ρ x hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, g, rfl, hb⟩ := hs a
  change ρ (b * e g) x ∈ M ⊔ N
  rw [map_mul, mul_apply_eq_comp]
  have hcomm (t : G) (v : V) : ρ b (ρ (e t) v) = ρ (e t) (ρ b v) := by
    rw [← mul_apply_eq_comp, ← map_mul, (hb t).eq, map_mul, mul_apply_eq_comp]
  let P := M ⊓ (M ⊔ N).comap (ρ b)
  have hp : stable (ρ.comp e) P := by
    intro t v hv
    refine ⟨hM.1 t v hv.1, ?_⟩
    change ρ b (ρ (e t) v) ∈ M ⊔ N
    rw [hcomm]
    exact stable_sup (ρ.comp e) hM.1 hN t _ hv.2
  by_cases hpn : P ≠ ⊥
  · exact (hM.2.2 P hp inf_le_left hpn (hM.1 g x hxm)).2
  · have htr : stable (ρ.comp e) (M.map (ρ b)) := by
      intro t v hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      exact Submodule.mem_map.mpr ⟨_, hM.1 t w hw, hcomm t w⟩
    have hdis : Disjoint M (N ⊔ M.map (ρ b)) := by
      refine Submodule.disjoint_def.mpr ?_
      intro v hvm hv
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
      have hwp : w ∈ P := by
        refine ⟨hw, ?_⟩
        change ρ b w ∈ M ⊔ N
        exact Submodule.mem_sup.mpr ⟨v, hvm, -y, N.neg_mem hy, by rw [← hyz]; abel⟩
      have hwz := (Submodule.mem_bot E).mp (show w ∈ (⊥ : Submodule E V) by
        rw [← not_ne_iff.mp hpn]
        exact hwp)
      rw [hwz, map_zero, add_zero] at hyz
      exact Submodule.disjoint_def.mp hd v hvm (hyz ▸ hy)
    have hle := hmax _ (stable_sup (ρ.comp e) hN htr) hdis le_sup_left
    exact (show N ≤ M ⊔ N from le_sup_right) (hle
      ((show M.map (ρ b) ≤ N ⊔ M.map (ρ b) from le_sup_right)
        (Submodule.mem_map.mpr ⟨_, hM.1 g x hxm, rfl⟩)))

def subrep (M : Submodule E V) (hm : stable r M) : Subrepresentation r :=
  ⟨M, fun g _ hx => hm g _ hx⟩

omit [CharZero E] [TopologicalSpace G] in
theorem irreducible (M : Submodule E V) (hm : simple r M) :
    (subrep r M hm.1).toRepresentation.IsIrreducible := by
  let s : Representation E G M := (subrep r M hm.1).toRepresentation
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hm.2.1
  have : Nontrivial (Subrepresentation s) := by
    refine ⟨⊥, ⊤, fun he => ?_⟩
    exact (bot_ne_top (α := Submodule E M)) (congrArg Subrepresentation.toSubmodule he)
  change IsSimpleOrder (Subrepresentation s)
  refine IsSimpleOrder.mk ?_
  intro P
  have hinj := Submodule.map_injective_of_injective M.subtype_injective
  by_cases hbot : P.toSubmodule.map M.subtype = ⊥
  · left
    apply Subrepresentation.ext
    exact hinj (hbot.trans (Submodule.map_bot M.subtype).symm)
  right
  have hstable : stable r (P.toSubmodule.map M.subtype) := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨s g y, P.apply_mem_toSubmodule g hy, rfl⟩
  have hle := M.map_subtype_le P.toSubmodule
  have heq := le_antisymm hle (hm.2.2 _ hstable hle hbot)
  apply Subrepresentation.ext
  exact hinj (heq.trans M.map_subtype_top.symm)

omit [CharZero E] [TopologicalSpace G] in
theorem retraction (M N : Submodule E V) (hm : stable r M) (hn : stable r N)
    (hd : IsCompl M N) :
    ∃ f : V →ₗ[E] M, (∀ x : M, f x = x) ∧
      ∀ g x, f (r g x) = (subrep r M hm).toRepresentation g (f x) := by
  refine ⟨M.projectionOnto N hd, Submodule.projectionOnto_apply_left hd, ?_⟩
  intro g x
  have hx : x ∈ M ⊔ N := by rw [hd.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, map_add, map_add, Submodule.projectionOnto_apply_of_mem_right hd hz,
    Submodule.projectionOnto_apply_of_mem_right hd (hn g z hz), add_zero, add_zero,
    Submodule.projectionOnto_apply_of_mem_left hd hy,
    Submodule.projectionOnto_apply_of_mem_left hd (hm g y hy)]
  rfl

include hs hr hc in
theorem extract [ρ.IsIrreducible] (hf : fixed (ρ.comp e) K)
    (U : Submodule E V) (hU : stable (ρ.comp e) U) (hne : U ≠ ⊥)
    (hd : FiniteDimensional E (U ⊓ invariants (ρ.comp e) K : Submodule E V)) :
    ∃ (M : Submodule E V) (hm : stable (ρ.comp e) M), M ≤ U ∧
      (subrep (ρ.comp e) M hm).toRepresentation.IsIrreducible ∧
      ∃ f : V →ₗ[E] M, f ≠ 0 ∧ (∀ x : M, f x = x) ∧
        ∀ g x, f (ρ (e g) x) = (subrep (ρ.comp e) M hm).toRepresentation g (f x) := by
  obtain ⟨M, hle, hsimple⟩ := simple_inside (ρ.comp e) K U hU hne hd
    (detects ρ e K hs hr hc hf)
  obtain ⟨N, hN, hmn⟩ := complement ρ e hs M hsimple
  obtain ⟨p, hp, he⟩ := retraction (ρ.comp e) M N hsimple.1 hN hmn
  refine ⟨M, hsimple.1, hle, irreducible _ M hsimple, p, ?_, hp, he⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff M).mp hsimple.2.1
  intro heq
  have hz := hp ⟨x, hx⟩
  rw [heq] at hz
  exact hx0 (congrArg Subtype.val hz.symm)

end General

open RestrictedProduct RestrictedProductLevelSplit
open scoped RestrictedProduct
variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
  (ρ : Representation E (Πʳ i, [G i, K i]) V)
  (J : ∀ i, Subgroup (G i))

theorem coordinate_splits (i : ι) : splits (mulSingleMonoidHom K i) := by
  intro a
  let c := mulSingleMonoidHom K i (a i)
  refine ⟨a * c⁻¹, a i, (inv_mul_cancel_right a c).symm, away_commute K i _ ?_⟩
  change a i * (mulSingle K i (a i) i)⁻¹ = 1
  rw [mulSingle_eq_same, mul_inv_cancel]

variable [∀ i, TopologicalSpace (G i)] [CharZero E] [ρ.IsIrreducible]
  (hr : smooth ρ) (hc : ∀ i, IsCompact (J i : Set (G i)))
  (hf : fixed ρ (level K J ∅)) (hd : FiniteDimensional E (invariants ρ (level K J ∅)))

include hr hc hf hd in
theorem at_place (i : ι) :
    ∃ (M : Submodule E V) (s : Representation E (G i) M),
      M ≤ invariants ρ (level K J {i}) ∧ s.IsIrreducible ∧ smooth s ∧
      (∀ g (x : M), (s g x : V) = ρ (mulSingleMonoidHom K i g) x) ∧
      ∃ f : V →ₗ[E] M, f ≠ 0 ∧ (∀ x : M, f x = x) ∧
        ∀ g x, f (ρ (mulSingleMonoidHom K i g) x) = s g (f x) := by
  let e := mulSingleMonoidHom K i
  let r : Representation E (G i) V := ρ.comp e
  let U := invariants ρ (level K J {i})
  have hs : smooth r := fun x =>
    (hr x).comp_continuous (isEmbedding_mulSingle_of_topology K i).continuous
  have hU : stable r U := by
    intro a x hx g
    change ρ g.val (ρ (mulSingleMonoidHom K i a) x) = _
    have hgi := g.property.1 i (Finset.mem_singleton_self _)
    rw [← mul_apply_eq_comp, ← map_mul, (away_commute K i g.val hgi a).eq,
      map_mul, mul_apply_eq_comp, show ρ g.val x = x from hx g]
    rfl
  obtain ⟨x, hx, hfix⟩ := hf
  have hne : U ≠ ⊥ := by
    have hu : x ∈ U := fun g => hfix g.val ⟨by simp, g.property.2⟩
    intro he
    rw [he] at hu
    exact hx ((Submodule.mem_bot E).mp hu)
  have hfi : fixed r (J i) := by
    refine ⟨x, hx, fun a ha => hfix (e a) ⟨by simp, fun j => ?_⟩⟩
    change mulSingle K i a j ∈ J j
    by_cases he : j = i
    · subst j
      rwa [mulSingle_eq_same]
    · rw [mulSingle_eq_of_ne K _ he]
      exact (J j).one_mem
  have hdim : FiniteDimensional E (U ⊓ invariants r (J i) : Submodule E V) := by
    apply Submodule.finiteDimensional_of_le (S₂ := invariants ρ (level K J ∅))
    intro y hy g
    exact combine K ρ J i ∅ (Finset.notMem_empty i) y
      (fun a ha => hy.1 ⟨a, ha⟩) (fun a ha => hy.2 ⟨a, ha⟩) g.val g.property
  obtain ⟨M, hm, hle, hirr, hret⟩ :=
    extract ρ e (J i) (coordinate_splits K i) hs (hc i) hfi U hU hne hdim
  refine ⟨M, (subrep r M hm).toRepresentation, hle, hirr, ?_, fun _ _ => rfl, hret⟩
  intro y
  exact (IsLocallyConstant.iff_eventually_eq _).2 fun a =>
    ((hs y.val).eventually_eq a).mono fun _ h => Subtype.ext h

include hr hc hf hd in
theorem local_factors :
    ∃ (M : ι → Submodule E V) (σ : ∀ i, Representation E (G i) (M i)),
      (∀ i, (σ i).IsIrreducible) ∧ (∀ i, smooth (σ i)) ∧ factors K ρ σ ∧
      (∀ i, M i ≤ invariants ρ (level K J {i})) ∧
      (∀ i g (x : M i), (σ i g x : V) = ρ (mulSingleMonoidHom K i g) x) ∧
      {i | ¬ fixed (σ i) (K i)}.Finite ∧
      ∀ L : ∀ i, Subgroup (G i), (∀ i, IsCompact (L i : Set (G i))) →
        {i | ¬ L i ≤ K i}.Finite → (fixed ρ (level K L ∅) ↔ ∀ i, fixed (σ i) (L i)) := by
  choose M σ h using at_place K ρ J hr hc hf hd
  have hfac : factors K ρ σ := by
    intro i
    obtain ⟨f, hne, _, he⟩ := (h i).2.2.2.2
    exact ⟨f, hne, he⟩
  have hirr : ∀ i, (σ i).IsIrreducible := fun i => (h i).2.1
  obtain ⟨x, hx, _⟩ := hf
  have : Nontrivial V := ⟨x, 0, hx⟩
  exact ⟨M, σ, hirr, fun i => (h i).2.2.1, hfac, fun i => (h i).1,
    fun i => (h i).2.2.2.1, cofinite_fixed K ρ σ hfac hr,
    fun L => global_iff K ρ σ L hfac hr⟩

end Liuxiv.LocalFactorExtraction
end
