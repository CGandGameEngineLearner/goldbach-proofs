import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.NhdsWithin

noncomputable section
namespace Liuxiv.HeckeFiniteExcursion
variable (R : Type) [CommRing R] {k : Type} [Field k] [Algebra R k]
    {J I Γ W : Type} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace k]
    [IsTopologicalRing k] [T2Space k] [Fintype I]
    {U D V : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup D] [Module k D] [AddCommGroup V] [Module k V]

def finitePart (T : J → Module.End k V) (x : V) : Prop :=
  letI := Module.compHom V (algebraMap R k)
  ∃ L : Submodule R V, L.FG ∧ x ∈ L ∧ ∀ j y, y ∈ L → T j y ∈ L

def stable (T : J → Module.End k V) (ρ : (I → Γ) →* Module.End k V) : Prop :=
  ∀ x, finitePart R T x →
    (∀ g, finitePart R T (ρ g x)) ∧
    ∃ (n : ℕ) (v : Fin n → V) (c : (I → Γ) → Fin n → k),
      Continuous c ∧ ∀ g, ρ g x = ∑ i, c g i • v i

def valid (T : J → Module.End k D) (S : J → Module.End k V)
    (sp : D →ₗ[k] V) (ρ : (I → Γ) →* Module.End k V) (a : U →ₗ[k] D) : Prop :=
  (∀ j x, sp (T j x) = S j (sp x)) ∧
  (∀ x, finitePart R S x → ∃! y, finitePart R T y ∧ sp y = x) ∧
  stable R S ρ ∧ ∀ x, finitePart R T (a x)

def realizes (T : J → Module.End k D) (sp : D →ₗ[k] V)
    (ρ : (I → Γ) →* Module.End k V) (a : U →ₗ[k] D) (b : D →ₗ[k] U)
    (g : I → Γ) (E : Module.End k U) : Prop :=
  ∀ x, ∃ y, finitePart R T y ∧ sp y = ρ g (sp (a x)) ∧ E x = b y

/- Jihao Liu, 2612.0205v1, Theorem 4.2, pp. 24–27, and proposal 17043.
Transport one common finitely generated lattice along an intertwiner. -/
omit [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] in
private theorem finite_map (T : J → Module.End k D) (S : J → Module.End k V)
    (f : D →ₗ[k] V) (hf : ∀ j x, f (T j x) = S j (f x)) {x : D}
    (hx : finitePart R T x) : finitePart R S (f x) := by
  let _ := Module.compHom D (algebraMap R k)
  let _ := Module.compHom V (algebraMap R k)
  let F : D →ₗ[R] V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c y => f.map_smul (algebraMap R k c) y }
  obtain ⟨L, hL, hmem, hT⟩ := hx
  refine ⟨L.map F, hL.map F, ⟨x, hmem, rfl⟩, ?_⟩
  rintro j _ ⟨y, hy, rfl⟩
  exact ⟨T j y, hT j y hy, hf j y⟩

private def finiteSpace (T : J → Module.End k V) : Submodule k V := by
  let _ := Module.compHom V (algebraMap R k)
  refine Submodule.ofLinearComb {x | finitePart R T x} ?_ ?_
  · refine ⟨0, ⊥, Submodule.fg_bot, Submodule.zero_mem _, ?_⟩
    intro j y hy
    rw [Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact Submodule.zero_mem _
  · intro x hx y hy a b
    -- The coefficients are in k, so first transport the R-submodules by scaling.
    have scale (c : k) (w : V) (hw : finitePart R T w) : finitePart R T (c • w) := by
      apply finite_map R T T (LinearMap.lsmul k V c) _ hw
      intro j z
      exact ((T j).map_smul c z).symm
    -- The sum is a single finitely generated module stable under every operator.
    obtain ⟨L, hL, hu, hl⟩ := scale a x hx
    obtain ⟨N, hN, hv, hn⟩ := scale b y hy
    refine ⟨L ⊔ N, hL.sup hN, Submodule.mem_sup.mpr ⟨_, hu, _, hv, rfl⟩, ?_⟩
    intro j z hz
    obtain ⟨u, hLu, v, hNv, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, hl j u hLu, _, hn j v hNv, rfl⟩

/- A scalar orbit coefficient is continuous without a topology on V. -/
omit [Fintype I] [T2Space k] in
private theorem coefficient (T : J → Module.End k V) (ρ : (I → Γ) →* Module.End k V)
    (h : stable R T ρ) (x : V) (hx : finitePart R T x) (l : V →ₗ[k] k) :
    Continuous fun g => l (ρ g x) := by
  obtain ⟨n, v, c, hc, he⟩ := (h x hx).2
  have eq : (fun g => l (ρ g x)) = fun g => ∑ i, c g i * l (v i) := by
    funext g
    simp only [he g, map_sum, map_smul, smul_eq_mul]
  rw [eq]
  exact continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp hc).mul_const _

/- Split only the restriction of sp to the finite part of D. This gives a
linear extension whose values are needed only on the finite part of V. -/
omit [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] in
private theorem finite_inverse (T : J → Module.End k D) (S : J → Module.End k V)
    (sp : D →ₗ[k] V) (hint : ∀ j x, sp (T j x) = S j (sp x))
    (unique : ∀ x, finitePart R S x → ∃! y, finitePart R T y ∧ sp y = x) :
    ∃ F : V →ₗ[k] D, ∀ x, finitePart R S x → finitePart R T (F x) ∧ sp (F x) = x := by
  let L := finiteSpace R T
  let A := sp.comp L.subtype
  have inj : Function.Injective A := by
    intro u v huv
    apply Subtype.ext
    exact (unique (sp u.val) (finite_map R T S sp hint u.property)).unique
      ⟨u.property, rfl⟩ ⟨v.property, huv.symm⟩
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨L.subtype.comp B, ?_⟩
  intro x hx
  obtain ⟨y, ⟨hy, rfl⟩, _⟩ := unique x hx
  have eq : B (sp y) = (⟨y, hy⟩ : L) := DFunLike.congr_fun hB (⟨y, hy⟩ : L)
  change finitePart R T (B (sp y)).val ∧ sp (B (sp y)).val = sp y
  rw [eq]
  exact ⟨hy, rfl⟩

omit [Fintype I] [T2Space k] [IsTopologicalRing k] in
private theorem realized_unique (T : J → Module.End k D) (S : J → Module.End k V)
    (sp : D →ₗ[k] V) (ρ : (I → Γ) →* Module.End k V)
    (a : U →ₗ[k] D) (b : D →ₗ[k] U) (h : valid R T S sp ρ a)
    (g : I → Γ) {E E' : Module.End k U}
    (hE : realizes R T sp ρ a b g E) (hE' : realizes R T sp ρ a b g E') : E = E' := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy, hys, he⟩ := hE x
  obtain ⟨z, hz, hzs, he'⟩ := hE' x
  have hs := finite_map R T S sp h.1 (h.2.2.2 x)
  have heq : y = z := (h.2.1 _ ((h.2.2.1 _ hs).1 g)).unique ⟨hy, hys⟩ ⟨hz, hzs⟩
  rw [he, he', heq]

-- State the full list of parameters to retain the prescribed instances in their original order.
theorem operator (R : Type) [CommRing R] {k : Type} [Field k] [Algebra R k]
    {J I Γ : Type} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace k]
    [IsTopologicalRing k] [T2Space k] [Fintype I]
    {U D V : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup D] [Module k D] [AddCommGroup V] [Module k V]
    (T : J → Module.End k D) (S : J → Module.End k V)
    (sp : D →ₗ[k] V) (ρ : (I → Γ) →* Module.End k V)
    (a : U →ₗ[k] D) (b : D →ₗ[k] U) (h : valid R T S sp ρ a) :
    (∃! L : Submodule k D, ∀ x, x ∈ L ↔ finitePart R T x) ∧
    ∃! E : (I → Γ) → Module.End k U,
      (∀ g, realizes R T sp ρ a b g (E g)) ∧
      ∀ x (l : U →ₗ[k] k), Continuous fun g => l (E g x) := by
  constructor
  · refine ⟨finiteSpace R T, fun _ => Iff.rfl, ?_⟩
    intro L hL
    exact Submodule.ext hL
  obtain ⟨F, hF⟩ := finite_inverse R T S sp h.1 h.2.1
  let E := fun g => b.comp (F.comp ((ρ g).comp (sp.comp a)))
  have hs (x : U) := finite_map R T S sp h.1 (h.2.2.2 x)
  have hr (g : I → Γ) : realizes R T sp ρ a b g (E g) := by
    intro x
    have hy := hF _ ((h.2.2.1 _ (hs x)).1 g)
    exact ⟨_, hy.1, hy.2, rfl⟩
  refine ⟨E, ⟨hr, ?_⟩, ?_⟩
  · intro x l
    exact coefficient R S ρ h.2.2.1 _ (hs x) (l.comp (b.comp F))
  · intro E' he'
    exact funext fun g => realized_unique R T S sp ρ a b h g (he'.1 g) (hr g)

variable {D' V' : Type} [AddCommGroup D'] [Module k D'] [AddCommGroup V'] [Module k V']

def split (T : J → Module.End k V) (T' : J → Module.End k V')
    (i : V →ₗ[k] V') (p : V' →ₗ[k] V) : Prop :=
  (∀ x, p (i x) = x) ∧ (∀ j x, i (T j x) = T' j (i x)) ∧
    ∀ j y, p (T' j y) = T j (p y)

omit [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] in
private theorem split_finite (T : J → Module.End k D) (T' : J → Module.End k D')
    (i : D →ₗ[k] D') (p : D' →ₗ[k] D) (h : split T T' i p) (x : D) :
    finitePart R T' (i x) ↔ finitePart R T x := by
  constructor
  · intro hx
    have hp := finite_map R T' T p h.2.2 hx
    rw [h.1 x] at hp
    exact hp
  · exact finite_map R T T' i h.2.1

/- Equality of all scalar coefficients on the dense set determines each
vector. Only coefficients of the orbits need to be continuous. -/
omit [Fintype I] in
private theorem extend_action (S : J → Module.End k V) (S' : J → Module.End k V')
    (ρ : (I → Γ) →* Module.End k V) (ρ' : (I → Γ) →* Module.End k V')
    (st : stable R S ρ) (st' : stable R S' ρ') (j : V →ₗ[k] V')
    (hj : ∀ x, finitePart R S x → finitePart R S' (j x))
    (w : W → Γ) (dense : DenseRange w)
    (weil : ∀ (g : I → W) x, finitePart R S x →
      ρ' (w ∘ g) (j x) = j (ρ (w ∘ g) x)) :
    ∀ g x, finitePart R S x → ρ' g (j x) = j (ρ g x) := by
  have hd : DenseRange (fun u : I → W => w ∘ u) :=
    DenseRange.piMap (f := fun _ : I => w) fun _ => dense
  intro g x hx
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  have hL := coefficient R S' ρ' st' (j x) (hj x hx) l
  have hR := coefficient R S ρ st x hx (l.comp j)
  apply congrFun (hd.equalizer hL hR ?_) g
  funext u
  exact congrArg l (weil u x hx)

theorem comparison (T : J → Module.End k D) (S : J → Module.End k V)
    (T' : J → Module.End k D') (S' : J → Module.End k V')
    (sp : D →ₗ[k] V) (sp' : D' →ₗ[k] V')
    (ρ : (I → Γ) →* Module.End k V) (ρ' : (I → Γ) →* Module.End k V')
    (a : U →ₗ[k] D) (b : D →ₗ[k] U) (a' : U →ₗ[k] D') (b' : D' →ₗ[k] U)
    (h : valid R T S sp ρ a) (h' : valid R T' S' sp' ρ' a')
    (i : D →ₗ[k] D') (p : D' →ₗ[k] D) (j : V →ₗ[k] V') (q : V' →ₗ[k] V)
    (hd : split T T' i p) (hv : split S S' j q)
    (spec : ∀ x, sp' (i x) = j (sp x))
    (create : ∀ x, a' x = i (a x)) (kill : ∀ x, b' (i x) = b x)
    (w : W → Γ) (dense : DenseRange w)
    (weil : ∀ (g : I → W) x, finitePart R S x →
      ρ' (w ∘ g) (j x) = j (ρ (w ∘ g) x)) :
    (∀ x, finitePart R T' (i x) ↔ finitePart R T x) ∧
    (∀ x, finitePart R S' (j x) ↔ finitePart R S x) ∧
    (∀ y, finitePart R S' y → finitePart R S (q y)) ∧
    (∀ g x, finitePart R S x → ρ' g (j x) = j (ρ g x)) ∧
    ∀ g, ∃! E : Module.End k U,
      realizes R T sp ρ a b g E ∧ realizes R T' sp' ρ' a' b' g E := by
  have hD := split_finite R T T' i p hd
  have hV := split_finite R S S' j q hv
  have hG := extend_action R S S' ρ ρ' h.2.2.1 h'.2.2.1 j
    (fun x => (hV x).mpr) w dense weil
  refine ⟨hD, hV, fun _ => finite_map R S' S q hv.2.2, hG, ?_⟩
  intro g
  obtain ⟨E, ⟨hE, _⟩, _⟩ := (operator R T S sp ρ a b h).2
  refine ⟨E g, ⟨hE g, ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, hy, hsp, he⟩ := hE g x
    refine ⟨i y, (hD y).mpr hy, ?_, ?_⟩
    · have hx := finite_map R T S sp h.1 (h.2.2.2 x)
      rw [spec, hsp, create, spec, hG _ _ hx]
    · rw [kill, he]
  · intro F hF
    exact realized_unique R T S sp ρ a b h g hF.1 (hE g)

end Liuxiv.HeckeFiniteExcursion
end
