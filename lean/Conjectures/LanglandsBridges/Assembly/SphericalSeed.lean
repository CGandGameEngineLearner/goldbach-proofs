import Conjectures.LanglandsBridges.Assembly.MinimalChart
import Conjectures.LanglandsBridges.Assembly.Core.Cosets
namespace V1Assembly
open LiuAssembly LiuSynthesis
noncomputable section
set_option maxHeartbeats 2400000
variable {G X W : Type} [Group G] [CommGroup X] [Group W]

theorem sphericalReps (K : Subgroup G) (a : G) {n : ℕ} {p : Fin n → G} (hp : Reps K a n p) :
    (∀ k ∈ K, ∃ e : Equiv.Perm (Fin n), ∀ i, (p (e i))⁻¹*k*p i ∈ K) ∧
    (∀ i, ∃ k ∈ K, ∃ h ∈ K, p i = k*a*h) ∧
    (∃ i, a⁻¹ * p i ∈ K) := by
  have mem (i) := (hp.1 (p i)).mpr ⟨i, by simp⟩
  refine ⟨?_,fun i => DoubleCoset.mem_doubleCoset.mp (mem i),?_⟩
  · intro k hk
    let q := fun i => k * p i
    have hq : Reps K a n q := left_translate K hp hk
    choose f hf using fun i => (hp.1 (q i)).mp ((hq.1 (q i)).mpr ⟨i, by simp⟩)
    choose g hg using fun i => (hq.1 (p i)).mp (mem i)
    have gf (i) : g (f i) = i := hq.2 _ _ (by
      simpa [mul_assoc] using K.mul_mem (hg (f i)) (hf i))
    have fg (i) : f (g i) = i := hp.2 _ _ (by
      simpa [mul_assoc] using K.mul_mem (hf (g i)) (hg i))
    refine ⟨⟨f,g,gf,fg⟩,fun i => ?_⟩
    rw [mul_assoc]
    exact hf i
  · obtain ⟨i,hi⟩ := (hp.1 a).mp (DoubleCoset.mem_doubleCoset.mpr ⟨1,K.one_mem,1,K.one_mem,by simp⟩)
    exact ⟨i, by simpa using K.inv_mem hi⟩

structure SphericalSeed (K : Subgroup G) (X : Type) [CommGroup X] where
  finite : ∀ j, Small K j
  B : Subgroup G
  b : G → B
  l : B →* X
  d : B →* ℝ
  dec : ∀ x, (b x).val⁻¹*x ∈ K
  unit : ∀ u : B, u.val ∈ K → l u = 1 ∧ d u = 1
  pos : ∀ u, 0 < d u

namespace SphericalSeed
variable {K : Subgroup G} (s : SphericalSeed K X)
def f (x : G) := monomialWeight s.l s.d (s.b x)
def poly (j : G) := ∑ i, s.f ((partition K j (s.finite j)).b i)
theorem right (x k : G) (hk : k ∈ K) : s.f (x*k) = s.f x := by
  let ω := monomialWeight s.l s.d
  have hu (y : s.B) (h : y.val ∈ K) : ω y = 1 := by
    change MonoidAlgebra.single (s.l y) (s.d y : ℂ) = 1
    rw [(s.unit y h).1,(s.unit y h).2,Complex.ofReal_one]
    rfl
  have h := (iwasawaWeight K s.B s.b ω s.dec hu).1
  change ω (s.b (x*k)) = ω (s.b x)
  rw [← h,← h,QuotientGroup.mk_mul_of_mem _ hk]
theorem formula (j : G) {n : ℕ} {p : Fin n → G} (hp : Reps K j n p) :
    ∑ i, s.f (p i) = s.poly j :=
  sum_unique K s.f s.right hp (partition K j (s.finite j)).reps
def minimal (n : G → ℕ) (p : ∀ j, Fin (n j) → G) (hp : ∀ j, Reps K j (n j) (p j)) :
    MinimalChart K s.B s.poly n p :=
  ⟨s.b,s.l,s.d,s.dec,s.unit,s.pos,fun j => s.formula j (hp j)⟩
end SphericalSeed
#print axioms sphericalReps
#print axioms SphericalSeed.minimal
end
end V1Assembly
