
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetBidual
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondFrobenius

/-! # Stabilization of compressed central translations

All hypotheses on the filtration are group-theoretic. In the factorization
k aⁿ = u aⁿ t, u is the positive unipotent factor of k, while t is obtained
by contracting the opposite factor. No nilpotence bound is assumed.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.Casselman
open Jacquet Representation

variable {G M V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
    [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {p : Parabolic G M}

/-- A decreasing compact open basis. -/
structure Levels (G : Type*) [Group G] [TopologicalSpace G] where
  K : ℕ → OpenSubgroup G
  compact : ∀ i, IsCompact (K i : Set G)
  nested : Antitone K
  basis : ∀ J : OpenSubgroup G, ∃ i, K i ≤ J

/-- Contraction and the positive-first Iwahori factorization, with central
translation z in P and image a in G. -/
structure Positive (p : Parabolic G M) (L : Levels G) (z : p.P) : Prop where
  factor : ∀ i (n : ℕ) k, k ∈ L.K i →
    ∃ u : p.U, ∃ t ∈ L.K i, k * (z : G) ^ n = (u.val : G) * (z : G) ^ n * t ∧
      ∃ l ∈ L.K i, (z : G) * (u.val : G) = l * (z : G)
  contract : ∀ i (u : p.U), ∃ d : ℕ, ∀ n ≥ d, ∃ k ∈ L.K i,
    (z : G) ^ n * (u.val : G) = k * (z : G) ^ n
  central : ∀ m, Commute z (p.m m)

variable {L : Levels G} {z : p.P}

/-- Untwisted Levi translation on the quotient. -/
def shift (p : Parabolic G M) (ρ : Representation ℂ G V) :
    Representation ℂ p.P (Coinvariants (p.rad ρ)) :=
  let _ := p.normal
  Representation.toCoinvariants (ρ.comp p.P.subtype) p.U

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem shift_mk (x : V) : shift p ρ z (p.proj ρ x) = p.proj ρ (ρ z x) := rfl

def projector (L : Levels G) (h : Smooth ρ) (i : ℕ) : Module.End ℂ V :=
  project h (L.K i).toSubgroup (L.compact i)

theorem proj_mem (L : Levels G) (h : Smooth ρ) (i : ℕ) (x : V) :
    projector L h i x ∈ fixed ρ (L.K i) :=
  (mem_fixed _ _).mpr (project_fixed h (K := (L.K i).toSubgroup) (L.compact i) x)

def compressed (L : Levels G) (h : Smooth ρ) (a : G) (i : ℕ) : Module.End ℂ V :=
  projector L h i ∘ₗ ρ a

namespace Positive

variable (D : Positive p L z) (h : Smooth ρ)

include D in
theorem intertwine (i : ℕ) (x : V) (hx : x ∈ fixed ρ (L.K i)) :
    p.proj ρ (compressed L h z i x) = shift p ρ z (p.proj ρ x) := by
  refine project_const h (K := (L.K i).toSubgroup) (L.compact i) (p.proj ρ) (ρ z x)
    (p.proj ρ (ρ z x)) fun k hk => ?_
  obtain ⟨u,t,ht,e,_⟩ := D.factor i 1 k hk
  rw [pow_one] at e
  rw [← mul_apply_eq_comp (ρ k), ← map_mul, e, map_mul, mul_apply_eq_comp,
    (mem_fixed _ _).mp hx _ ht, map_mul, mul_apply_eq_comp]
  exact Coinvariants.mk_self_apply (p.rad ρ) u (ρ z x)

include D in
theorem power (i n : ℕ) (x : V) (hx : x ∈ fixed ρ (L.K i)) :
    (compressed L h z i ^ n) x = projector L h i (ρ ((z : G) ^ n) x) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, map_one]
    exact (toFixed_id (L.K i) (L.compact i) h x hx).symm
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', map_mul, mul_apply_eq_comp]
    refine project_const h (K := (L.K i).toSubgroup) (L.compact i)
      (compressed L h z i) _ _ fun k hk => ?_
    obtain ⟨u,t,ht,e,l,hl,el⟩ := D.factor i n k hk
    rw [← mul_apply_eq_comp (ρ k), ← map_mul, e, map_mul, mul_apply_eq_comp,
      (mem_fixed _ _).mp hx _ ht, map_mul, mul_apply_eq_comp]
    change projector L h i (ρ z (ρ (u.val : G) (ρ ((z : G) ^ n) x))) = _
    rw [← mul_apply_eq_comp (ρ z), ← map_mul, el, map_mul, mul_apply_eq_comp]
    exact project_translate h (K := (L.K i).toSubgroup) (L.compact i) _ _ hl

include D in
theorem kill (i : ℕ) {x : V} (hx : p.proj ρ x = 0) :
    ∃ d : ℕ, ∀ n ≥ d, projector L h i (ρ ((z : G) ^ n) x) = 0 := by
  have hx' := (Coinvariants.mk_eq_zero (p.rad ρ)).mp hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨u,w⟩, rfl⟩ := hv
    obtain ⟨d, hd⟩ := D.contract i u
    refine ⟨d, fun n hn => ?_⟩
    obtain ⟨k,hk,e⟩ := hd n hn
    change projector L h i (ρ ((z : G) ^ n) (ρ (u.val : G) w - w)) = 0
    rw [map_sub, map_sub, sub_eq_zero, ← mul_apply_eq_comp (ρ ((z : G) ^ n)), ← map_mul, e, map_mul,
      mul_apply_eq_comp]
    exact project_translate h (K := (L.K i).toSubgroup) (L.compact i) _ _ hk
  | zero => exact ⟨0, fun n _ => by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨max a b, fun n hn => by rw [map_add, map_add, ha n (le_trans (le_max_left _ _) hn),
      hb n (le_trans (le_max_right _ _) hn), add_zero]⟩
  | smul c x _ hx =>
    obtain ⟨d,hd⟩ := hx
    exact ⟨d, fun n hn => by rw [map_smul, map_smul, hd n hn, smul_zero]⟩

include D in
theorem uniform (a : Admissible ρ) (i : ℕ) :
    ∃ d : ℕ, ∀ x ∈ fixed ρ (L.K i), p.proj ρ x = 0 →
      ∀ n ≥ d, (compressed L h z i ^ n) x = 0 := by
  let B := fixed ρ (L.K i) ⊓ LinearMap.ker (p.proj ρ)
  have := a _ (L.compact i)
  have hle : B ≤ fixed ρ (L.K i) := inf_le_left
  have : FiniteDimensional ℂ B :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := ℂ) (M := B))
  have hd (b : B) : ∃ d : ℕ, ∀ n ≥ d, (compressed L h z i ^ n) b.val = 0 := by
    obtain ⟨d,hd⟩ := D.kill h i (x := b.val) b.property.2
    exact ⟨d, fun n hn => by rw [D.power h i n _ b.property.1, hd n hn]⟩
  let d : B → ℕ := fun b => (hd b).choose
  refine ⟨s.sup d, fun x hx he n hn => ?_⟩
  have hz : ⊤ ≤ LinearMap.ker (((compressed L h z i) ^ n) ∘ₗ B.subtype) := by
    rw [← hs, Submodule.span_le]
    exact fun b hb => (hd b).choose_spec n (le_trans (Finset.le_sup (f := d) hb) hn)
  exact hz (show (⟨x,hx,he⟩ : B) ∈ (⊤ : Submodule ℂ B) from trivial)

/-- Casselman's stabilization tower, with the actual coinvariant quotient and
compressed translates at each compact open level. -/
def tower (D : Positive p L z) (h : Smooth ρ) (a : Admissible ρ) :
    Tower V (Coinvariants (p.rad ρ)) where
  q := p.proj ρ
  onto := Coinvariants.mk_surjective _
  A := ρ z
  S := shift p ρ z
  inj := Function.LeftInverse.injective (f := shift p ρ z) (g := shift p ρ z⁻¹)
    (fun x => (shift p ρ).inv_self_apply z x)
  K i := fixed ρ (L.K i)
  nested := by
    intro i j hij v hv
    exact (mem_fixed _ _).mpr fun g hg => (mem_fixed _ _).mp hv g (L.nested hij hg)
  smooth x := by
    obtain ⟨J,hJ⟩ := h x
    obtain ⟨i,hi⟩ := L.basis J
    exact ⟨i,(mem_fixed _ _).mpr fun g hg => hJ g (hi hg)⟩
  admissible i := a _ (L.compact i)
  T := compressed L h z
  stable i x _ := proj_mem L h i (ρ z x)
  intertwine := D.intertwine h
  cut i := (D.uniform h a i).choose
  nil i := (D.uniform h a i).choose_spec

end Positive
end LanglandsAutomorphic.TateAndAdjoint.Casselman
