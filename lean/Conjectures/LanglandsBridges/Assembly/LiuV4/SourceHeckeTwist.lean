import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceTwistAuto
namespace LiuGlobalTransfer.Form
variable {A H : Type} [Group A] [Group H] (ψ : A →* ℂˣ) (i : H →* A)
  (K : Subgroup H) (f : A → ℂ)
set_option maxHeartbeats 6000000

theorem twistSpherical (triv : ∀ b ∈ K, ψ (i b) = 1) :
    (∃ g ∈ cyclic (twistLinear ψ f), g ≠ 0 ∧ ∀ b ∈ K, rightReg A (i b) g = g) ↔
    ∃ g ∈ cyclic f, g ≠ 0 ∧ ∀ b ∈ K, rightReg A (i b) g = g := by
  rw [twistCyclic]
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,ne,fx⟩
    exact ⟨g,hg,fun e => ne (by rw [e,map_zero]),fun b h => (twistFixed _ _ (triv b h) _).mp (fx b h)⟩
  rintro ⟨g,hg,ne,fx⟩
  exact ⟨_,⟨g,hg,rfl⟩,fun e => ne (twistInjective ψ (e.trans (map_zero _).symm)),
    fun b h => (twistFixed _ _ (triv b h) _).mpr (fx b h)⟩

theorem twistHecke (triv : ∀ b ∈ K, ψ (i b) = 1)
    (b : H) (R : Finset H) (hr : ∀ y ∈ R, y ∈ DoubleCoset.doubleCoset b K K)
    (φ : H → ℂ)
    (eigen : ∀ g ∈ cyclic f, (∀ a ∈ K, rightReg A (i a) g = g) →
      (∑ y ∈ R, rightReg A (i y) g) = (∑ y ∈ R, φ y) • g) :
    ∀ g ∈ cyclic (twistLinear ψ f), (∀ a ∈ K, rightReg A (i a) g = g) →
      (∑ y ∈ R, rightReg A (i y) g) = (∑ y ∈ R, (ψ (i y)).val * φ y) • g := by
  rw [twistCyclic]
  rintro _ ⟨g,hg,rfl⟩ fix
  have eq := eigen g hg (fun a ha => (twistFixed _ _ (triv a ha) _).mp (fix a ha))
  have value (y) (hy : y ∈ R) : ψ (i y) = ψ (i b) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := hr y hy
    obtain ⟨x,hx,z,hz,rfl⟩ := hu
    obtain rfl : z = b := hz
    simp only [map_mul,triv x hx,triv v hv,one_mul,mul_one]
  simp_rw [twistShift]
  rw [Finset.sum_congr rfl (fun y hy => congrArg (fun t : ℂˣ => t.val • twistLinear ψ
    (rightReg A (i y) g)) (value y hy)), ← Finset.smul_sum,← map_sum,eq,map_smul,smul_smul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y hy => by rw [value y hy])
#print axioms twistSpherical
#print axioms twistHecke
end LiuGlobalTransfer.Form
