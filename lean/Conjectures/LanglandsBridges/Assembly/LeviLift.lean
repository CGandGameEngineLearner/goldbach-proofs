import Conjectures.LanglandsBridges.Assembly.GraphAction
namespace V1Assembly
set_option maxHeartbeats 4200000
variable {G M : Type} [Group G] [Group M]

theorem cosetTransport {N H J : Subgroup G} (le : N ≤ H)
    {x : G} (hx : x ∈ Subgroup.normalizer (N : Set G))
    {a b : G} (h : DoubleCoset.mk N J a = DoubleCoset.mk N J b) :
    DoubleCoset.mk H J (x*a) = DoubleCoset.mk H J (x*b) := by
  obtain ⟨n,hn,k,hk,rfl⟩ := DoubleCoset.eq.mp h
  exact DoubleCoset.eq.mpr ⟨x*n*x⁻¹,le ((hx n).mp hn),k,hk,by group⟩

theorem leviPermutation {N J : Subgroup G} {K : Subgroup M}
    (ι : M →* G) (hk : ∀ k ∈ K, ι k ∈ J)
    (hn : ∀ m, ι m ∈ Subgroup.normalizer (N : Set G))
    (sep : ∀ x y, DoubleCoset.mk N J (ι x) = DoubleCoset.mk N J (ι y) →
      (↑x : M ⧸ K) = ↑y)
    {n : ℕ} (g : Fin n → G) (a : Fin n → M)
    (ha : ∀ j, DoubleCoset.mk N J (g j) = DoubleCoset.mk N J (ι (a j)))
    (hp : ∀ k ∈ J, ∃ e : Equiv.Perm (Fin n), ∀ j, (g (e j))⁻¹*k*g j ∈ J)
    (k : M) (h : k ∈ K) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, (↑(k * a j) : M ⧸ K) = ↑(a (e j)) := by
  obtain ⟨e,he⟩ := hp _ (hk k h)
  refine ⟨e,fun j => sep _ _ ?_⟩
  rw [map_mul,← ha]
  refine (cosetTransport (le_refl N) (hn k) (ha j)).symm.trans ?_
  symm
  exact DoubleCoset.eq.mpr ⟨1,N.one_mem,_,he j,by group⟩

theorem leviCover {H J : Subgroup G} (K : Subgroup M)
    (ι : M →* G) (hk : ∀ k ∈ K, ι k ∈ J) (b : G) :
    ∃ u : M ⧸ K → Cosets H J, ∀ m : M, u ↑m = DoubleCoset.mk H J (b * ι m) := by
  refine ⟨fun x => DoubleCoset.mk H J (b * ι x.out),fun m => ?_⟩
  obtain ⟨j,hj⟩ := QuotientGroup.mk_out_eq_mul K m
  symm
  refine DoubleCoset.eq.mpr ⟨1,H.one_mem,_,hk _ j.property,?_⟩
  rw [hj,map_mul,one_mul,mul_assoc]
#print axioms leviPermutation
end V1Assembly
