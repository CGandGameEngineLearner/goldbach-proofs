import Conjectures.LanglandsBridges.Assembly.AdjointCuspLink
import Conjectures.LanglandsBridges.Assembly.OrbitPairLink

namespace LiuCuspLink
open AdjointSatake LiuOrbitLink
open scoped Classical
noncomputable section
variable {G : Type} [Group G] {Γ K : Subgroup G} {P Z : Type}

/-- The same weighted samples are used in both boundary elimination and
excursion pairing. A reduction bound concerns the geometry, not a function. -/
structure Rows (k : Type) [Field k] (e : k ≃+* ℂ) (Γ K : Subgroup G) (P Z : Type) where
  len : P → Z → ℕ
  arg : ∀ p z, Fin (len p z) → Orbit Γ K
  wt : ∀ p z, Fin (len p z) → k
  massOne : ∀ p z, ∑ i, wt p z i = 1
  realWt : ∀ p z i, e.symm (star (e (wt p z i))) = wt p z i
  small : Finset (Orbit Γ K)
  collapse : ∀ x ∉ small, ∃ p z, ∀ i, arg p z i = x

namespace Rows
variable {k : Type} [Field k] {e : k ≃+* ℂ} (R : Rows k e Γ K P Z)

def space : Submodule k (Orbit Γ K → k) where
  carrier := {f | ∀ p z, ∑ i, R.wt p z i * f (R.arg p z i) = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg p z; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hf p z,hg p z,add_zero]
  smul_mem' := by
    intro c f hf p z
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,hf p z,mul_zero]

theorem support (f : R.space) (y) (hy : f.val y ≠ 0) : y ∈ R.small := by
  by_contra hn
  obtain ⟨p,z,eq⟩ := R.collapse y hn
  have h : ∑ i, R.wt p z i * f.val (R.arg p z i) = 0 := f.property p z
  simp only [eq,← Finset.sum_mul,R.massOne,one_mul] at h
  exact hy h

theorem finiteDim : FiniteDimensional k R.space := by
  let ev : R.space →ₗ[k] (R.small → k) := {
    toFun f x := f.val x.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective ev
  intro f g h
  ext x
  by_cases hx : x ∈ R.small
  · exact congrFun h ⟨x,hx⟩
  · exact (not_ne_iff.mp (mt (R.support f x) hx)).trans (not_ne_iff.mp (mt (R.support g x) hx)).symm

def encode : R.space →ₗ[k] (Orbit Γ K →₀ k) where
  toFun f := Finsupp.ofSupportFinite f.val (R.small.finite_toSet.subset fun x h => R.support f x h)
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

theorem conjugate (f : R.space) : (fun x => e.symm (star (e (f.val x)))) ∈ R.space := by
  intro p z
  have h : ∑ i, R.wt p z i * f.val (R.arg p z i) = 0 := f.property p z
  simpa only [map_sum,map_mul,star_sum,star_mul,R.realWt,star_zero,map_zero,mul_comm] using
    congrArg (fun z => e.symm (star (e z))) h

attribute [local instance] Packet.grp Packet.av Packet.mv Packet.ah Packet.mh Packet.ad Packet.md
variable [CharZero k]

/-- The datum f is an unrestricted orbit function. Neither finite support,
finite dimensionality, nor a conjugate test vector is supplied by the caller. -/
theorem joint [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {W PiG I : Type} [Group W] [TopologicalSpace PiG]
    (ι : W → PiG) (r : I → ℕ) (fin : FiniteMass Γ K)
    (f : Orbit Γ K → k) (nf : f ≠ 0)
    (periods : ∀ p z, ∑ i, R.wt p z i * f (R.arg p z i) = 0)
    (A : ∀ i, (Fin (r i) → PiG) → Module.End k R.space)
    (c : ∀ i, (Fin (r i) → PiG) → k)
    (p : ∀ i, Packet (W := Fin (r i) → W) (⊤ : Submodule k (Orbit Γ K →₀ k)))
    (dense : DenseRange ι) (comm : ∀ i l g h, Function.Commute (A i g) (A l h))
    (cont : ∀ i v y, Continuous (fun g => (A i g v).val y)) (cc : ∀ i, Continuous (c i))
    (onPoint : ∀ i y, (p i).P (p i).a₀ (Finsupp.single y 1) = f y / (mass Γ K y : k))
    (prescribed : ∀ i (w : Fin (r i) → W), c i (ι ∘ w) = (p i).ξ ((p i).δ w (p i).x))
    (realize : ∀ i (w : Fin (r i) → W) (g : (p i).G), (p i).q g = w → ∀ h : R.space,
       ∃ d : (p i).D, (p i).sp d = (p i).R g ((p i).sp ((p i).cr (R.encode h))) ∧
         (p i).an d = R.encode (A i (ι ∘ w) h)) :
    (Function.support f).Finite ∧ ∃ h : R.space, h ≠ 0 ∧ (Function.support h.val).Finite ∧
      ∀ i t, A i t h = c i t • h := by
  let v : R.space := ⟨f,periods⟩
  have := R.finiteDim
  let j := R.encode.codRestrict (⊤ : Submodule k (Orbit Γ K →₀ k)) (fun _ => trivial)
  have nv : v ≠ 0 := fun e => nf (congrArg Subtype.val e)
  obtain ⟨h,nh,eq⟩ := (jointFromOrbits e ι r R.space j (fun _ _ => rfl)
    v R.small (mass Γ K) A c p dense nv (R.support v) (fun y _ => mass_pos fin y)
    (R.conjugate v) comm cont cc onPoint prescribed realize).2.2
  exact ⟨R.small.finite_toSet.subset fun x h => R.support v x h,h,nh,
    R.small.finite_toSet.subset fun x hx => R.support h x hx,eq⟩

/-- Transfer only the finite algebraic constant-term identities through e.
No comparison between the topology on k and the archimedean one occurs. -/
theorem fromComplexPeriods [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    {W PiG H : Type} [Group W] [Group PiG] [TopologicalSpace PiG] [Group H] [TopologicalSpace H]
    (ι : W →* PiG) (δ : PiG →* H) (hδ : Continuous δ)
    (test : ∀ n : ℕ, Set ((Fin n → H) → k))
    (ht : ∀ n, ∀ u ∈ test n, Continuous u)
    (fin : FiniteMass Γ K) (f : Orbit Γ K → k) (nf : f ≠ 0)
    (periods : ∀ p z, ∑ i, e (R.wt p z i) * e (f (R.arg p z i)) = 0)
    (A : ∀ n, ↥(test n) → (Fin n → PiG) → Module.End k R.space)
    (p : ∀ n, ↥(test n) → Packet (W := Fin n → W) (⊤ : Submodule k (Orbit Γ K →₀ k)))
    (dense : DenseRange ι) (comm : ∀ n u l v g h, Function.Commute (A n u g) (A l v h))
    (cont : ∀ n u v y, Continuous (fun g => (A n u g v).val y))
    (onPoint : ∀ n u y, (p n u).P (p n u).a₀ (Finsupp.single y 1) = f y / (mass Γ K y : k))
    (prescribed : ∀ n (u : ↥(test n)) (w : Fin n → W),
      u.val (δ ∘ (ι ∘ w)) = (p n u).ξ ((p n u).δ w (p n u).x))
    (realize : ∀ n u (w : Fin n → W) (g : (p n u).G), (p n u).q g = w → ∀ h : R.space,
      ∃ d : (p n u).D, (p n u).sp d = (p n u).R g ((p n u).sp ((p n u).cr (R.encode h))) ∧
        (p n u).an d = R.encode (A n u (ι ∘ w) h)) :
    (Function.support f).Finite ∧ ∃ h : R.space, h ≠ 0 ∧ (Function.support h.val).Finite ∧
      ∀ n (u : ↥(test n)) (t : Fin n → PiG), A n u t h = u.val (δ ∘ t) • h := by
  have zero (a z) : ∑ i, R.wt a z i * f (R.arg a z i) = 0 := by
    apply e.injective
    rw [map_sum,map_zero]
    simpa only [map_mul] using periods a z
  let I := Σ n, ↥(test n)
  have cc (i : I) : Continuous (fun g : Fin i.1 → PiG => i.2.val (δ ∘ g)) :=
    (ht _ _ i.2.property).comp (continuous_pi fun j => hδ.comp (continuous_apply j))
  obtain ⟨sf,h,nh,sh,eq⟩ := R.joint ι (fun i : I => i.1) fin f nf zero
    (fun i => A i.1 i.2) (fun i t => i.2.val (δ ∘ t)) (fun i => p i.1 i.2) dense
    (fun i l => comm i.1 i.2 l.1 l.2) (fun i => cont i.1 i.2) cc
    (fun i => onPoint i.1 i.2) (fun i => prescribed i.1 i.2) (fun i => realize i.1 i.2)
  exact ⟨sf,h,nh,sh,fun n u t => eq ⟨n,u⟩ t⟩

#print axioms joint
#print axioms fromComplexPeriods
end Rows
end
end LiuCuspLink
