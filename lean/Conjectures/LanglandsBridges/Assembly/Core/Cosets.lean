import Conjectures.LanglandsBridges.Assembly.Core.Local

open LiuSynthesis
namespace LiuAssembly
noncomputable section
variable {H : Type} [Group H] (K : Subgroup H)

/-- The image in right cosets is finite. No normality is used. -/
def Small (a : H) : Prop :=
  (Set.range (fun k : K => (↑(k.val * a) : H ⧸ K))).Finite

theorem small {a : H} [TopologicalSpace H] [IsTopologicalGroup H]
    (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H)) : Small K a := by
  let f (k : K) : H ⧸ K := ↑(k.val * a)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have : DiscreteTopology (H ⧸ K) := QuotientGroup.discreteTopology ho
  have h : Continuous f := QuotientGroup.continuous_mk.comp (continuous_subtype_val.mul continuous_const)
  exact (isCompact_range h).finite_of_discrete

theorem projected_small {L : Type} [Group L] (pr : H →* L) (a : H)
    (h : Small K a) : Small (K.map pr) (pr a) := by
  let f : H ⧸ K → L ⧸ K.map pr := fun x => ↑(pr x.out)
  apply Set.Finite.subset (h.image f)
  rintro _ ⟨k,rfl⟩
  obtain ⟨k,hk,e⟩ := k.property
  refine ⟨_,⟨⟨k,hk⟩,rfl⟩,?_⟩
  change (↑(pr (QuotientGroup.mk (s := K) (k*a)).out) : L ⧸ K.map pr) = _
  obtain ⟨u,hu⟩ := QuotientGroup.mk_out_eq_mul K (k*a)
  rw [hu,map_mul,QuotientGroup.mk_mul_of_mem _ (show pr u ∈ K.map pr from ⟨u,u.property,rfl⟩),
    map_mul,e]

structure Partition (a : H) where
  n : ℕ
  b : Fin n → H
  reps : Reps K a n b

def partition (a : H) (h : Small K a) : Partition K a := by
  classical
  let f (k : K) : H ⧸ K := ↑(k.val * a)
  let := (show (Set.range f).Finite from h).fintype
  let e := (Fintype.equivFin (Set.range f)).symm
  let n := Fintype.card (Set.range f)
  choose u hu using fun i : Fin n => (e i).property
  let b (i : Fin n) := (u i).val * a
  have he (i : Fin n) : (↑(b i) : H ⧸ K) = (e i).val := hu i
  refine ⟨n,b,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨k,hk,r,hr,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
      obtain ⟨i,hi⟩ := e.surjective ⟨f ⟨k,hk⟩,⟨⟨k,hk⟩,rfl⟩⟩
      refine ⟨i,QuotientGroup.eq.mp ?_⟩
      rw [he,hi,QuotientGroup.mk_mul_of_mem _ hr]
    · rintro ⟨i,hi⟩
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨(u i).val,(u i).property,_,hi,(mul_inv_cancel_left (b i) z).symm⟩
  · intro i j hij
    apply e.injective
    exact Subtype.ext ((he i).symm.trans ((QuotientGroup.eq.mpr hij).trans (he j)))

theorem Partition.card_ne_zero {a : H} (C : Partition K a) : (C.n : ℂ) ≠ 0 := by
  have h : a ∈ DoubleCoset.doubleCoset a K K :=
    DoubleCoset.mem_doubleCoset.mpr ⟨1,K.one_mem,1,K.one_mem,by simp⟩
  obtain ⟨i,_⟩ := (C.reps.1 _).mp h
  exact Nat.cast_ne_zero.mpr (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt).ne'

theorem left_translate {a : H} {n : ℕ} {b : Fin n → H} (hb : Reps K a n b)
    {k : H} (hk : k ∈ K) : Reps K a n (fun i => k * b i) := by
  constructor
  · intro z
    have h : z ∈ DoubleCoset.doubleCoset a K K ↔ k⁻¹*z ∈ DoubleCoset.doubleCoset a K K := by
      constructor
      · intro hz
        obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
        exact DoubleCoset.mem_doubleCoset.mpr ⟨_,K.mul_mem (K.inv_mem hk) hx,y,hy,by simp [mul_assoc]⟩
      intro hz
      obtain ⟨x,hx,y,hy,he⟩ := DoubleCoset.mem_doubleCoset.mp hz
      exact DoubleCoset.mem_doubleCoset.mpr ⟨_,K.mul_mem hk hx,y,hy,by
        simpa only [mul_inv_cancel_left,mul_assoc] using congrArg (k * ·) he⟩
    rw [h,hb.1]
    simp only [mul_inv_rev,mul_assoc]
  · intro i j hij
    apply hb.2
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hij

theorem sum_left {a : H} {n : ℕ} {b : Fin n → H} (hb : Reps K a n b)
    (f : H → ℂ) (hf : ∀ u ∈ K, ∀ g, f (g*u) = f g) (g : H) {k : H} (hk : k ∈ K) :
    ∑ i, f (g*k*b i) = ∑ i, f (g*b i) := by
  simpa only [mul_assoc] using sum_unique K (fun r => f (g*r))
    (fun t u hu => by simpa only [mul_assoc] using hf u hu (g*t)) (left_translate K hb hk) hb

end
end LiuAssembly
#print axioms LiuAssembly.partition
#print axioms LiuAssembly.projected_small
#print axioms LiuAssembly.sum_left
