import Conjectures.LanglandsBridges.Assembly.LiuV4.ParabolicBase
namespace LiuGlobalTransfer.Parabolic
open ICv
set_option maxHeartbeats 3000000
variable {I B E : Type} [Fintype I] [DecidableEq I]
  [Field B] [IsAlgClosed B] [Field E]
  {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (G I B)}

def Upper {R : Type} [CommRing R] (e : I → ℤ) (x : M I R) :=
  ∀ i j, e i < e j → x i j = 0
def Radical {R : Type} [CommRing R] (e : I → ℤ) (x : M I R) :=
  ∀ i j, e i ≤ e j → x i j = (1 : M I R) i j

theorem upperBlock {R : Type} [CommRing R] (e : I → ℤ) (c x : G I R) :
    Upper e (c.val*x.val*c.inv) ↔ Block (fun i j => e i < e j) c x := by
  have z (i j : I) (h : e i < e j) : (1 : M I R) i j = 0 :=
    Matrix.one_apply_ne (fun he => (ne_of_lt h) (congrArg e he))
  exact ⟨fun a i j h => (a i j h).trans (z i j h).symm,fun a i j h => (a i j h).trans (z i j h)⟩

theorem localConjugacy (ι : B →+* E) (hH : ∀ g, g ∈ H ↔ good S g)
    (e b : I → ℤ) (c y : G I B)
    (h : ∀ x ∈ H, (Upper e (c.inv*x.val*c.val) ↔ Upper b (y.val*x.val*y.inv)) ∧
      (Radical e (c.inv*x.val*c.val) ↔ Radical b (y.val*x.val*y.inv)))
    {x : G I E} (hx : good S x) :
    (Upper e ((mp ι c).inv*x.val*(mp ι c).val) ↔
     Upper b ((mp ι y).val*x.val*(mp ι y).inv)) ∧
    (Radical e ((mp ι c).inv*x.val*(mp ι c).val) ↔
     Radical b ((mp ι y).val*x.val*(mp ι y).inv)) := by
  have hp : ∀ z ∈ H, Block (fun i j => e i < e j) c⁻¹ z ↔ Block (fun i j => b i < b j) y z :=
    fun z hz => (upperBlock e c⁻¹ z).symm.trans (((h z hz).1).trans (upperBlock b y z))
  have hu : ∀ z ∈ H, Block (fun i j => e i ≤ e j) c⁻¹ z ↔ Block (fun i j => b i ≤ b j) y z :=
    fun z hz => (h z hz).2
  have p := blockIff ι hH hp hx
  have u := blockIff ι hH hu hx
  rw [map_inv] at p u
  exact ⟨(upperBlock e (mp ι c)⁻¹ x).trans (p.trans (upperBlock b (mp ι y) x).symm),u⟩

def Vanishes {A : Type} [Group A] (f : A → ℂ) (U : A → Prop) :=
  ∀ x : A, ∃ R : Finset A, R.Nonempty ∧ (∀ y ∈ R, U y) ∧
    ∀ z, U z → (∑ y ∈ R, f (y*z*x)) = 0

theorem conjugateVanishing {A : Type} [Group A] {f : A → ℂ} {U V : A → Prop}
    (a : A) (left : ∀ x, f (a*x) = f x) (eq : ∀ z, U z ↔ V (a*z*a⁻¹))
    (h : Vanishes f V) : Vanishes f U := by
  classical
  intro x
  obtain ⟨R,ne,mem,zero⟩ := h (a*x)
  let e := (MulAut.conj a).symm.toEquiv.toEmbedding
  refine ⟨R.map e,ne.map,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    apply (eq _).mpr
    change V (MulAut.conj a ((MulAut.conj a).symm z))
    rw [MulEquiv.apply_symm_apply]
    exact mem z hz
  intro z hz
  rw [Finset.sum_map,← zero _ ((eq _).mp hz)]
  refine Finset.sum_congr rfl fun y _ => ?_
  change f (a⁻¹*y*a*z*x) = _
  rw [← left (a⁻¹*y*a*z*x)]
  congr 1
  group
end LiuGlobalTransfer.Parabolic
