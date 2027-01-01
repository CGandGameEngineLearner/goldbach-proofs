import Conjectures.LanglandsBridges.Assembly.OrbitCuspSpace

namespace LiuCuspLink
open AdjointSatake
noncomputable section
variable {G k : Type} [Group G] [Field k] {Γ K : Subgroup G}

/-- The left quotient Γ∖G is implemented as G/Γ via inversion. -/
def leftOrbit (Γ K : Subgroup G) (x : G ⧸ Γ) : Orbit Γ K :=
  DoubleCoset.mk Γ K x.out⁻¹

theorem leftOrbit_mk (g : G) : leftOrbit Γ K (QuotientGroup.mk g⁻¹) = DoubleCoset.mk Γ K g := by
  obtain ⟨a,ha⟩ := QuotientGroup.mk_out_eq_mul Γ g⁻¹
  unfold leftOrbit
  rw [ha,mul_inv_rev,inv_inv]
  exact DoubleCoset.mk_mem_mul (H := Γ) (K := K) a⁻¹ g

def leftFunction (h : Orbit Γ K → k) : G ⧸ Γ → k := h ∘ leftOrbit Γ K

theorem leftFunction_ne {h : Orbit Γ K → k} (hn : h ≠ 0) : leftFunction h ≠ 0 := by
  intro eq
  apply hn
  funext z
  have hz := congrFun eq (QuotientGroup.mk z.out⁻¹)
  simpa only [leftFunction,Function.comp_apply,leftOrbit_mk,DoubleCoset.out_eq',Pi.zero_apply] using hz

omit [Field k] in
theorem leftFunction_right (h : Orbit Γ K → k) (g a : G) (ha : a ∈ K) :
    leftFunction h (QuotientGroup.mk (g*a)⁻¹) = leftFunction h (QuotientGroup.mk g⁻¹) := by
  simp only [leftFunction,Function.comp_apply,leftOrbit_mk]
  exact congrArg h (DoubleCoset.mk_mul_mem (H := Γ) (K := K) ⟨a,ha⟩ g)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem compactOnLeft (h : Orbit Γ K → k) (hs : (Function.support h).Finite)
    (hk : IsCompact (K : Set G)) : IsCompact (Function.support (leftFunction h)) := by
  let f := fun z : Orbit Γ K => fun a : G => (QuotientGroup.mk ((z.out * a)⁻¹) : G ⧸ Γ)
  have eq : Function.support (leftFunction h) = ⋃ z ∈ Function.support h, f z '' (K : Set G) := by
    ext x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    let z := DoubleCoset.mk Γ K g⁻¹
    have he : leftFunction h (QuotientGroup.mk g) = h z := by
      simpa only [inv_inv,leftFunction,Function.comp_apply] using congrArg h (leftOrbit_mk (Γ := Γ) (K := K) g⁻¹)
    constructor
    · intro hx
      have hz : z ∈ Function.support h := by rwa [Function.mem_support,he] at hx
      obtain ⟨a,ha,b,hb,eqb⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' z)
      refine Set.mem_iUnion₂.mpr ⟨z,hz,b,hb,?_⟩
      apply QuotientGroup.eq.mpr
      have hg : g = (a * z.out * b)⁻¹ := by rw [← eqb,inv_inv]
      rw [inv_inv,hg,mul_assoc a,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
      exact Γ.inv_mem ha
    · intro hx
      obtain ⟨y,hy,a,ha,ey⟩ := Set.mem_iUnion₂.mp hx
      rw [Function.mem_support,← ey]
      change leftFunction h (QuotientGroup.mk (y.out*a)⁻¹) ≠ 0
      rw [leftFunction_right h _ a ha]
      simpa only [leftFunction,Function.comp_apply,leftOrbit_mk,DoubleCoset.out_eq'] using
        (show h y ≠ 0 from hy)
  rw [eq]
  exact hs.isCompact_biUnion fun z _ => hk.image (by unfold f; fun_prop)

namespace Rows
open LiuOrbitLink
attribute [local instance] Packet.grp Packet.av Packet.mv Packet.ah Packet.mh Packet.ad Packet.md
variable {P Z : Type} {e : k ≃+* ℂ} [CharZero k] (R : Rows k e Γ K P Z)

theorem compactJoint [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    {W PiG H : Type} [Group W] [Group PiG] [TopologicalSpace PiG] [Group H] [TopologicalSpace H]
    (hk : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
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
    ∃ h : R.space, leftFunction h.val ≠ 0 ∧ IsCompact (Function.support (leftFunction h.val)) ∧
      (∃ L : Subgroup G, IsOpen (L : Set G) ∧ IsCompact (L : Set G) ∧ K ≤ L ∧
        ∀ a ∈ L, ∀ g, leftFunction h.val (QuotientGroup.mk (g*a)⁻¹) = leftFunction h.val (QuotientGroup.mk g⁻¹)) ∧
      (∀ q z, ∑ i, R.wt q z i * leftFunction h.val
        (QuotientGroup.mk ((R.arg q z i).out)⁻¹) = 0) ∧
      ∀ n (u : ↥(test n)) (t : Fin n → PiG),
        leftFunction (A n u t h).val = u.val (δ ∘ t) • leftFunction h.val := by
  obtain ⟨_,h,hn,hs,eq⟩ := R.fromComplexPeriods ι δ hδ test ht fin f nf periods A p dense comm cont onPoint prescribed realize
  have nz : h.val ≠ 0 := fun he => hn (Subtype.ext he)
  refine ⟨h,leftFunction_ne nz,compactOnLeft _ hs hk,⟨K,ho,hk,le_rfl,fun a ha g => leftFunction_right _ g a ha⟩,?_,?_⟩
  · intro q z
    simp only [leftFunction,Function.comp_apply,leftOrbit_mk,DoubleCoset.out_eq']
    exact h.property q z
  · intro n u t
    rw [eq]
    rfl

#print axioms compactJoint
end Rows
#print axioms compactOnLeft
end
end LiuCuspLink
