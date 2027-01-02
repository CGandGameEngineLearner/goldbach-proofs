import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspFiniteEntries
namespace LiuGlobalTransfer.Parabolic
set_option maxHeartbeats 6000000
variable {I R A : Type} [Fintype I] [DecidableEq I] [CommRing R] [Group A]

def CommonAverage (U : A → Prop) : Prop :=
  (∀ a b, U a → U b → U (a*b)) ∧
  ∀ S : Finset A, (∀ a ∈ S, U a) →
    ∃ T : Finset A, T.Nonempty ∧ (∀ b ∈ T, U b) ∧ ∀ a ∈ S, ∀ b ∈ T, a*b ∈ T

theorem commonAverage (ρ : A →* Matrix I I R) (e : I → ℤ) (hi : Function.Injective ρ)
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) R] :
    CommonAverage (fun x => Radical e (ρ x)) := by
  classical
  constructor
  · intro a b ha hb
    let S := {x | Radical e (ρ x)}
    apply radicalClosed ρ e S (fun _ h => h)
    exact (Submonoid.closure S).mul_mem (Submonoid.subset_closure ha) (Submonoid.subset_closure hb)
  intro S hS
  let T := Submonoid.closure (S : Set A)
  let X := fun i j => (fun a => ρ a i j) '' (T : Set A)
  have hf (i j) : (X i j).Finite := entryFinite ρ e p _ S.finite_toSet hS i j
  have fi : Finite T := by
    let D := fun i j => ↥(X i j)
    let : ∀ i j, Finite (D i j) := fun i j => Set.finite_coe_iff.mpr (hf i j)
    let u : T → ∀ i j, D i j := fun a i j => ⟨ρ a.val i j,a.val,a.property,rfl⟩
    apply Finite.of_injective u
    intro a b h
    exact Subtype.ext (hi (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrFun h i) j)))
  have ht : (T : Set A).Finite := Set.finite_coe_iff.mp fi
  refine ⟨ht.toFinset,⟨1,ht.mem_toFinset.mpr T.one_mem⟩,?_,?_⟩
  · exact fun b hb => radicalClosed ρ e _ hS (ht.mem_toFinset.mp hb)
  · exact fun a ha b hb => ht.mem_toFinset.mpr
      (T.mul_mem (Submonoid.subset_closure ha) (ht.mem_toFinset.mp hb))

theorem enlarge {U : A → Prop} (hu : CommonAverage U)
    (f : A → ℂ) (x : A) (S T : Finset A) (hs : S.Nonempty)
    (hz : ∀ z, U z → (∑ y ∈ S, f (y*z*x)) = 0)
    (ht : ∀ t ∈ T, U t) (hm : ∀ y ∈ S, ∀ t ∈ T, y*t ∈ T)
    (z : A) (h : U z) : (∑ t ∈ T, f (t*z*x)) = 0 := by
  classical
  have eq (y : A) (hy : y ∈ S) : (∑ t ∈ T, f (y*(t*z)*x)) = ∑ t ∈ T, f (t*z*x) := by
    have he : T.image (y * ·) = T := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.image_subset_iff.mpr (hm y hy)
      · exact (Finset.card_image_of_injective T (mul_right_injective y)).symm.le
    conv_rhs => rw [← he,Finset.sum_image (mul_right_injective y).injOn]
    simp only [mul_assoc]
  have total : (∑ t ∈ T, ∑ y ∈ S, f (y*(t*z)*x)) = 0 :=
    Finset.sum_eq_zero fun t h' => hz _ (hu.1 t z (ht t h') h)
  rw [Finset.sum_comm, Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul] at total
  exact (mul_eq_zero.mp total).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs))
#print axioms commonAverage
#print axioms enlarge
end LiuGlobalTransfer.Parabolic
