import Conjectures.LanglandsBridges.Assembly.LiuV4.TransportDesc

namespace LiuGlobalTransfer.SplitClosure
open MvPolynomial

variable {I J Γ B E : Type} [Field B] [Field E]
  (F : Type) [Field F] [Algebra F B]
  (γ : Γ → B ≃+* B) (σ : Γ → Equiv.Perm I) (τ : Γ → Equiv.Perm J)

def desc (x : Matrix I I B) : Prop :=
  (∀ i j, IsSeparable F (x i j)) ∧ ∀ g i j, x (σ g i) (σ g j) = γ g (x i j)

def loc [TopologicalSpace E] (e : B →+* E) : Set (Matrix I I E) :=
  closure {y | ∃ x, desc F γ σ x ∧ ∀ i j, y i j = e (x i j)}

def poly {R : Type} [Field R] (f : J → J → MvPolynomial (I × I) ℤ)
    (x : Matrix I I R) : Matrix J J R :=
  Matrix.of fun a b => eval₂ (Int.castRingHom R) (fun u => x u.1 u.2) (f a b)

theorem poly_map (f : J → J → MvPolynomial (I × I) ℤ)
    (e : B →+* E) (x : Matrix I I B) :
    poly f (x.map e) = (poly f x).map e := by
  ext i j
  simp only [poly,Matrix.of_apply,Matrix.map_apply]
  induction f i j using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => rw [eval₂_add,eval₂_add,hp,hq,map_add]
  | mul_X p k hp => rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X,hp,map_mul]

theorem poly_cont [TopologicalSpace E] [IsTopologicalRing E]
    (f : J → J → MvPolynomial (I × I) ℤ) :
    Continuous (poly f : Matrix I I E → Matrix J J E) := by
  apply continuous_matrix
  intro i j
  simp only [poly,Matrix.of_apply]
  induction f i j using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C];exact continuous_const
  | add p q hp hq => simp only [eval₂_add];exact hp.add hq
  | mul_X p u hp =>
    simp only [eval₂_mul,eval₂_X]
    exact hp.mul (continuous_id.matrix_elem _ _)

theorem poly_desc (f : J → J → MvPolynomial (I × I) ℤ)
    (heq : ∀ g (x : Matrix I I B) a b,
      poly f x (τ g a) (τ g b) =
        poly f (Matrix.of fun i j => x (σ g i) (σ g j)) a b)
    {x : Matrix I I B} (hx : desc F γ σ x) : desc F γ τ (poly f x) := by
  constructor
  · intro i j
    apply mem_separableClosure_iff.mp
    exact integerValue (separableClosure F B).toSubalgebra.toSubring
      (fun u : I × I => x u.1 u.2)
      (fun u => mem_separableClosure_iff.mpr (hx.1 _ _)) (f i j)
  · intro g i j
    rw [heq]
    exact integerEquiv (γ g) (fun u : I × I => x u.1 u.2)
      (fun u => x (σ g u.1) (σ g u.2)) (fun _ => hx.2 _ _ _) (f i j)

theorem poly_loc [TopologicalSpace E] [IsTopologicalRing E] (e : B →+* E)
    (f : J → J → MvPolynomial (I × I) ℤ)
    (heq : ∀ g (x : Matrix I I B) a b,
      poly f x (τ g a) (τ g b) =
        poly f (Matrix.of fun i j => x (σ g i) (σ g j)) a b) :
    Set.MapsTo (poly f) (loc F γ σ e) (loc F γ τ e) := by
  intro y hy
  apply map_mem_closure (poly_cont f) hy
  rintro z ⟨x,hx,hz⟩
  have he : z = x.map e := Matrix.ext hz
  rw [he,poly_map]
  exact ⟨poly f x,poly_desc F γ σ τ f heq hx, fun _ _ => rfl⟩

#print axioms poly_loc
end LiuGlobalTransfer.SplitClosure
