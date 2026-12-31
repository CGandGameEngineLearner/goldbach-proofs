
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetPair

/-! # From Iwahori factorization to the two stabilization towers

Uniform contraction on each compact piece of a closed radical follows by
a finite cover and stability under positive conjugation. Consequently a
fixed-level factorization and pointwise contraction suffice for descent.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.Casselman
open Jacquet Representation

variable {G M V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {p op : Parabolic G M} {L : Levels G} {z : p.P} {t : op.P}

/-- Closed radical contracted by a positive central Levi element. -/
structure Contraction (p : Parabolic G M) (L : Levels G) (z : p.P) : Prop where
  closed : IsClosed (Set.range (fun u : p.U => (u.val : G)))
  stable : ∀ i (u : p.U), (u.val : G) ∈ L.K i → ∃ v : p.U, (v.val : G) ∈ L.K i ∧
    (z : G) * (u.val : G) = (v.val : G) * (z : G)
  pointwise : ∀ i (u : p.U), ∃ n : ℕ, ∃ v : p.U, (v.val : G) ∈ L.K i ∧
    (z : G) ^ n * (u.val : G) = (v.val : G) * (z : G) ^ n
  central : ∀ m, Commute z (p.m m)

namespace Contraction
variable (D : Contraction p L z)

omit [IsTopologicalGroup G] in
include D in
theorem extend (i : ℕ) (u : p.U) {n : ℕ}
    (h : ∃ v : p.U, (v.val : G) ∈ L.K i ∧ (z : G)^n * (u.val : G) = (v.val : G) * (z : G)^n)
    (m : ℕ) (hm : n ≤ m) :
    ∃ v : p.U, (v.val : G) ∈ L.K i ∧ (z : G)^m * (u.val : G) = (v.val : G) * (z : G)^m := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨v,hv,e⟩ := ih
    obtain ⟨w,hw,ew⟩ := D.stable i v hv
    exact ⟨w,hw,by rw [pow_succ', mul_assoc, e, ← mul_assoc, ew, mul_assoc]⟩

omit [IsTopologicalGroup G] in
include D in
theorem shrink (i n : ℕ) (u : p.U) (hu : (u.val : G) ∈ L.K i) :
    ∃ v ∈ L.K i, (z : G)^n * (u.val : G) = v * (z : G)^n := by
  obtain ⟨v,hv,e⟩ := D.extend i u (n := 0) ⟨u,hu,by simp⟩ n (Nat.zero_le n)
  exact ⟨v.val,hv,e⟩

include D in
theorem uniform (i : ℕ) (J : OpenSubgroup G) :
    ∃ n : ℕ, ∀ u : p.U, (u.val : G) ∈ L.K i →
      ∃ v ∈ J, (z : G)^n * (u.val : G) = v * (z : G)^n := by
  obtain ⟨j,hj⟩ := L.basis J
  let S := (L.K i : Set G) ∩ Set.range (fun u : p.U => (u.val : G))
  have hs : IsCompact S := (L.compact i).inter_right D.closed
  let A : ℕ → Set G := fun n =>
    {x | (z : G)^n * x * ((z : G)^n)⁻¹ ∈ L.K j}
  have ho (n : ℕ) : IsOpen (A n) :=
    (L.K j).isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hcover : S ⊆ ⋃ n, A n := by
    rintro _ ⟨_,u,rfl⟩
    obtain ⟨n,v,hv,e⟩ := D.pointwise j u
    exact Set.mem_iUnion.mpr ⟨n, by
      change (z : G)^n * (u.val : G) * ((z : G)^n)⁻¹ ∈ L.K j
      rw [e, mul_inv_cancel_right]
      exact hv⟩
  obtain ⟨s,hs⟩ := hs.elim_finite_subcover A ho hcover
  refine ⟨s.sup id, fun u hu => ?_⟩
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hs (show (u.val : G) ∈ S from ⟨hu,u,rfl⟩))
  obtain ⟨hn,hm⟩ := Set.mem_iUnion.mp hn
  obtain ⟨v,_,e⟩ := D.extend i u (n := 0) ⟨u,hu,by simp⟩ n (Nat.zero_le n)
  change (z : G)^n * (u.val : G) * ((z : G)^n)⁻¹ ∈ L.K j at hm
  rw [e, mul_inv_cancel_right] at hm
  obtain ⟨w,hw,ew⟩ := D.extend j u (n := n) ⟨v,hm,e⟩ (s.sup id) (Finset.le_sup (f := id) hn)
  exact ⟨w.val,hj hw,ew⟩

/-- The ascending family of translated compact opens in the radical. -/
def stage (L : Levels G) (z : p.P) (i n : ℕ) : OpenSubgroup p.U :=
  OpenSubgroup.comap ((MulAut.conj ((z : G)^n)).toMonoidHom.comp
    (p.P.subtype.comp p.U.subtype))
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const) (L.K i)

def exhaustion (D : Contraction p L z) (i : ℕ) : Exhaustion p.U ℕ where
  K := stage L z i
  compact n := by
    have he : Topology.IsClosedEmbedding (fun u : p.U => (u.val : G)) :=
      ⟨Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal, D.closed⟩
    let a := (z : G)^n
    let f := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
    exact (f.isClosedEmbedding.comp he).isCompact_preimage (L.compact i)
  directed := by
    apply Monotone.directed_le
    apply monotone_nat_of_le_succ
    intro n u hu
    let v : p.U := ⟨z^n * u.val * (z^n)⁻¹, p.normal.conj_mem _ u.property _⟩
    have hv : (v.val : G) ∈ L.K i := hu
    obtain ⟨w,hw,he⟩ := D.stable i v hv
    change (z : G)^(n+1) * (u.val : G) * ((z : G)^(n+1))⁻¹ ∈ L.K i
    change (z : G) * ((z : G)^n * (u.val : G) * ((z : G)^n)⁻¹) = _ at he
    rw [pow_succ', mul_inv_rev, mul_assoc, ← mul_assoc (u.val : G),
      ← mul_assoc, ← mul_assoc, mul_assoc (z : G), mul_assoc (z : G),
      he, mul_inv_cancel_right]
    exact hw
  cover u := by
    obtain ⟨n,v,hv,e⟩ := D.pointwise i u
    refine ⟨n,?_⟩
    change (z : G)^n * (u.val : G) * ((z : G)^n)⁻¹ ∈ L.K i
    rw [e, mul_inv_cancel_right]
    exact hv

/-- Exactness for this parabolic without a separate exhaustion input. -/
theorem jacquet_exact {X : Type*} [AddCommGroup X] [Module ℂ X]
    {η : Representation ℂ G X} (D : Contraction p L z)
    (h : Smooth ρ) (k : Smooth σ) (l : Smooth η)
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap η)
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Function.Surjective g) :
    let _ := p.normal
    let F := normalizedMap p.U p.m p.d (onRadical p.P f)
    let H := normalizedMap p.U p.m p.d (onRadical p.P g)
    Function.Injective F ∧ Function.Exact F H ∧ Function.Surjective H := by
  let _ := p.normal
  exact normalized_exact p.U p.m p.d (D.exhaustion 0) (h.restrict p.P)
    (k.restrict p.P) (l.restrict p.P) (onRadical p.P f) (onRadical p.P g) hf he hg

end Contraction

/-- Iwahori decomposition in the order N M N⁻. Inversion reverses the order. -/
def Factor (p op : Parabolic G M) (L : Levels G) : Prop :=
  ∀ i k, k ∈ L.K i →
    ∃ u : p.U, (u.val : G) ∈ L.K i ∧ ∃ m, (p.m m : G) ∈ L.K i ∧
      ∃ v : op.U, (v.val : G) ∈ L.K i ∧ k = (u.val : G) * (p.m m : G) * (v.val : G)

omit [IsTopologicalGroup G] in
theorem Factor.reverse (F : Factor p op L) (he : ∀ m, (op.m m : G) = (p.m m : G)) :
    Factor op p L := by
  intro i k hk
  obtain ⟨u,hu,m,hm,v,hv,e⟩ := F i k⁻¹ ((L.K i).inv_mem hk)
  have h : (op.m m⁻¹ : G) = (p.m m : G)⁻¹ := by rw [he, map_inv]; rfl
  refine ⟨v⁻¹,(L.K i).inv_mem hv, m⁻¹,h.symm ▸ (L.K i).inv_mem hm,
    u⁻¹,(L.K i).inv_mem hu, ?_⟩
  rw [h, ← inv_inv k, e, mul_inv_rev, mul_inv_rev, ← mul_assoc]
  rfl

omit [IsTopologicalGroup G] in
theorem Factor.translate (F : Factor p op L) (D : Contraction p L z)
    (ht : (t : G) = (z : G)⁻¹)
    (i n : ℕ) (k : G) (hk : k ∈ L.K i) :
    ∃ u : p.U, (u.val : G) ∈ L.K i ∧ ∃ m, (p.m m : G) ∈ L.K i ∧
      ∃ v : op.U, (v.val : G) ∈ L.K i ∧ ∀ j : G,
      (t : G)^n * (v.val : G) = j * (t : G)^n →
        k * (z : G)^n = (u.val : G) * (z : G)^n * (p.m m : G) * j := by
  obtain ⟨u,hu,m,hm,v,hv,e⟩ := F i k hk
  refine ⟨u,hu,m,hm,v,hv,fun j hj => ?_⟩
  rw [ht, inv_pow, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← eq_mul_inv_iff_mul_eq.symm] at hj
  have ec : Commute ((z : G)^n) (p.m m : G) := ((D.central m).map p.P.subtype).pow_left n
  rw [e, mul_assoc, hj, ← mul_assoc, mul_assoc (u.val : G), ← ec.eq, ← mul_assoc]

omit [IsTopologicalGroup G] in
theorem Factor.positive (F : Factor p op L) (D : Contraction p L z)
    (E : Contraction op L t) (ht : (t : G) = (z : G)⁻¹) : Positive p L z where
  factor i n k hk := by
    obtain ⟨u,hu,m,hm,v,hv,he⟩ := F.translate D ht i n k hk
    obtain ⟨j,hj,ej⟩ := E.shrink i n v hv
    obtain ⟨l,hl,el⟩ := D.stable i u hu
    exact ⟨u,_,(L.K i).mul_mem hm hj,by rw [he _ ej, mul_assoc],l.val,hl,el⟩
  contract i u := by
    obtain ⟨n,hn⟩ := D.pointwise i u
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨v,hv,e⟩ := D.extend i u hn m hm
    exact ⟨v.val,hv,e⟩
  central := D.central

variable [TopologicalSpace M] [IsTopologicalGroup M]

/-- Input from the group and the topology, independent of any representation. -/
structure Iwahori (p op : Parabolic G M) (L : Levels G) (z : p.P) (t : op.P) : Prop where
  positive : Contraction p L z
  negative : Contraction op L t
  inverse : (t : G) = (z : G)⁻¹
  common : ∀ m, (op.m m : G) = (p.m m : G)
  modulus : ∀ m, p.d m * op.d m = 1
  split : Factor p op L
  left : LeviTopology p
  right : LeviTopology op
  induced : ∀ H : OpenSubgroup M, ∃ i, ∀ m, (p.m m : G) ∈ L.K i → m ∈ H

namespace Iwahori

variable (I : Iwahori p op L z t)

omit [IsTopologicalGroup G] [IsTopologicalGroup M] in
include I in
theorem opposite : Opposite p op L z t :=
  ⟨I.split.positive I.positive I.negative I.inverse,
    (I.split.reverse I.common).positive I.negative I.positive
      (by rw [I.inverse,inv_inv]), I.inverse, I.common, I.modulus⟩

omit [IsTopologicalGroup M] in
include I in
theorem shrinking : Shrinking p L z := by
  intro H _
  obtain ⟨D,hD⟩ := I.left.unramified
  obtain ⟨i,hi⟩ := I.induced (H ⊓ D)
  refine ⟨i, fun J => ?_⟩
  obtain ⟨n,hn⟩ := I.negative.uniform i J
  refine ⟨n,fun k hk => ?_⟩
  obtain ⟨u,_,m,hm,v,hv,he⟩ := I.split.translate I.positive I.inverse i n k hk
  obtain ⟨j,hj,e⟩ := hn v hv
  exact ⟨u,m,(hi m hm).1,hD m (hi m hm).2,j,hj,he j e⟩

/-- Functional form of Casselman duality for smooth admissible V. -/
def duality (hm : Pair.HasCompactOpen M) (h : Smooth ρ) (a : Admissible ρ) :
    Representation.Equiv (op.r (contra ρ)) (contra (p.r ρ)) :=
  I.opposite.duality hm h a I.left I.right I.shrinking

/-- The admissible second adjunction. W and its smooth dual are paired by
evaluation. The remaining induction input is a perfect invariant pairing
between the two induced representations. -/
def second (hm : Pair.HasCompactOpen M) (h : Smooth ρ) (a : Admissible ρ)
    {τ : Representation ℂ M W} (k : Smooth τ) (b : Admissible τ)
    (ind : Pair (V := p.sections τ) (D := p.sections (contra τ))
      (p.i τ) (p.i (contra τ))) :
    (p.i τ).IntertwiningMap ρ ≃ₗ[ℂ] τ.IntertwiningMap (op.r ρ) :=
  I.opposite.second hm h a I.left I.right I.shrinking (Pair.evaluationPair hm k b) ind

end Iwahori
end LanglandsAutomorphic.TateAndAdjoint.Casselman
