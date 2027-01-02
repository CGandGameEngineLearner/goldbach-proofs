import Conjectures.LanglandsBridges.Assembly.LiuFiniteData
namespace LiuGlobalTransfer
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000

def AdelicLevels : Prop := (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let N := fun (b : B₁) (x : A) => rad b.val x
    let ok := fun (U : Set P) (a : A) => (∀ v ∈ U, a v ∈ K v) ∧ (∀ v ∉ U, a v = 1)
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) ∧
    ∃ (J₀ : ℕ → Subgroup A) (pt : ℕ → ℕ → A) (C : B₁ → Subgroup A),
      Antitone J₀ ∧
      (∀ t, IsOpen (J₀ t : Set A) ∧ IsCompact (J₀ t : Set A)) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J₀ t ≤ L) ∧
      (∀ t x, ∃ i, (pt t i)⁻¹*x ∈ J₀ t) ∧
      (∀ U : Set P, ∃ L : ℕ → Subgroup A,
        (∀ t, IsOpen (L t : Set A) ∧ IsCompact (L t : Set A) ∧ ∀ a, ok U a → a ∈ L t) ∧
        ∀ D₀ : Subgroup A, IsOpen (D₀ : Set A) → (∀ a, ok U a → a ∈ D₀) → ∃ t, L t ≤ D₀) ∧
      (∀ b, IsCompact (C b : Set A) ∧ (∀ a ∈ C b, N b a) ∧
        ∀ y, N b y → ∃ δ, rat δ ∧ N b δ ∧ ∃ a ∈ C b, y = δ*a) ∧
      ∀ D₀ : Subgroup A, IsOpen (D₀ : Set A) →
      ∃ (lab : A → ℕ) (reps : ℕ → A → Finset A)
        (T : B₁ → A → Finset A) (S₀ : B₁ → Finset A → Finset A),
        (∀ x y, lab x = lab y ↔ ∃ δ, rat δ ∧ ∃ a ∈ D₀, y = δ*x*a) ∧
        (∀ x, ∀ a ∈ D₀, lab (x*a) = lab x) ∧
        (∀ δ, rat δ → ∀ x, lab (δ*x) = lab x) ∧
        (∀ t g, (∀ a ∈ reps t g, a ∈ J₀ t) ∧
          ∀ h ∈ J₀ t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g) ∈ D₀) ∧
        (∀ b x, (∀ a ∈ T b x, a ∈ C b) ∧
          ∀ h ∈ C b, ∃! a : ↥(T b x), (a.val*x)⁻¹*(h*x) ∈ D₀) ∧
        ∀ b W, (S₀ b W).Nonempty ∧ (∀ a ∈ S₀ b W, N b a) ∧
          (∃ L : Subgroup A, L ≤ C b ∧ (L : Set A) = (S₀ b W : Set A)) ∧
          ∀ x ∈ W,
            (∀ h ∈ C b, ∃ a ∈ S₀ b W, (a*x)⁻¹*(h*x) ∈ D₀) ∧
            ∀ y, N b y →
              (∃ e : Equiv.Perm ↥(S₀ b W), ∀ a : ↥(S₀ b W), ∃ δ, rat δ ∧ N b δ ∧
                ∃ u ∈ D₀, a.val*y*x = δ*(e a).val*x*u) ∧
              ∀ (k : Type) [Field k] (f : ℕ → k),
                (∑ a ∈ S₀ b W, f (lab (a*y*x))) = (∑ a ∈ S₀ b W, f (lab (a*x))) ∧
                ((T b x).card : k) * (∑ a ∈ S₀ b W, f (lab (a*y*x))) =
                  ((S₀ b W).card : k) * (∑ a ∈ T b x, f (lab (a*x))))

def QuotientData {A I B : Type} [Group A] [TopologicalSpace A]
    (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
    (R : I → Finset A) (eigen : I → ℂ) : Prop := by
  classical
  exact
    ∃ D : Subgroup A, IsOpen (D : Set A) ∧ (∀ a, good a → a∈D) ∧
    ∀ (J : ℕ → Subgroup A) (pt : ℕ → ℕ → A) (C₀ : B → Subgroup A)
      (lab : A → ℕ) (reps : ℕ → A → Finset A) (T₀ : B → A → Finset A),
      Antitone J →
      (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
      (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
      (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
      (∀ b, IsCompact (C₀ b : Set A) ∧ (∀ a ∈ C₀ b, rad b a) ∧
        ∀ y, rad b y → ∃ δ, rat δ ∧ rad b δ ∧ ∃ a ∈ C₀ b, y = δ*a) →
      (∀ x y, lab x = lab y ↔ ∃ δ, rat δ ∧ ∃ a ∈ D, y = δ*x*a) →
      (∀ t g, (∀ a∈reps t g, a∈J t) ∧
        ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
      (∀ b x, (∀ a ∈ T₀ b x, a ∈ C₀ b) ∧
        ∀ h ∈ C₀ b, ∃! a : ↥(T₀ b x), (a.val*x)⁻¹*(h*x) ∈ D) →
    ∃ (x₀ : A) (C : Subring ℂ) (c : I → C)
      (d : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
      (b : ∀ t i, Fin (m t i) → A),
    (∀ i, (c i : ℂ) = eigen i) ∧
    let avg := fun {k : Type} [Field k] (f : ℕ → k) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I)
        (N : Finset ℕ) (P : Finset B) (Y : Finset ℕ),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : ℕ → k)
        (z : ∀ t i, Fin (m t i) → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        (∀ t∈N, ∀ x g : Fin (d t + 1) → A,
          (∀ j, x j∈L ∧ g j∈L) →
          (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
        (elliptic →
          (∀ p∈P, ∀ x∈L, ((T₀ p x).card : k) ≠ 0 ∧
            (∑ a∈T₀ p x, f (lab (a*x))) = 0) ∧
          ∀ t∈N, ∀ i∈Y, ∀ x∈L, ∀ g∈L,
            (∑ j, z t i j * avg f t (x*b t i j) g) =
              avg f t (pt t i) g * f (lab x)))

def QuotientTests : Prop := (by
  classical
  exact
    ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
    let c := fun x:B => ∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom := {g:Γ | ∀ x,c x→ g x=x}
    let W := {g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (ρ:Γ→ L)
      (V:P→ ValuationSubring B) (σ τ:Γ →*  Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act := fun (g:Γ) (a:M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
    let stable := fun Y:Submodule k (I→ k) =>
      ∀ g∈W,C g→ ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
    let deg := fun (a:X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i,deg a (σ g i)=deg a i
    let simple := fun d:X × X => d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    p≠l→0 < n→ (∀ g,g∈G↔eqs g)→
    model B G w D→ model k L u (D.image Prod.swap)→
    (∀ d∈D,pair d.1 h≠0)→
    IsOpen (σ.ker:Set Γ)→ fix h→
    (∀ g:Γ,(C g↔τ g=1)∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
      ((∀ i,w (σ g i)=w i)→ C g))→
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t)→
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j)→
    (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val)→
    (∀ i j,ContinuousOn (fun g => (ρ g).val.val i j) geom)→
    (∃ A:Subalgebra (Padic l) k,FiniteDimensional (Padic l) A∧
      ∀ g∈W,∀ i j,(ρ g).val.val i j∈A)→
    (∀ Y,stable Y→ ∃ Y',stable Y'∧IsCompl Y Y')→
    let elliptic := ∃ R:Finset L,∀ b:L,
      (∀ g∈W,b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val)→
      ∃ a∈R,b*a⁻¹∈Subgroup.center L∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    (∀ v,(V v).comap (algebraMap F B)=v.val)→ Uᶜ.Finite→
    ∃ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)∧
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let ok := fun a : A => (∀ v∈U, a v∈K v) ∧ (∀ v ∉ U, a v=1)
    ∃ Λ : Set (Finset A × ℂ),
      QuotientData rat ok (fun b : B₁ => rad b.val) elliptic
        (fun i : Λ => i.val.1) (fun i : Λ => i.val.2) ∧
      ∀ v∈U,
        let fr := fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base := closure (Set.range fun x:F => inc v (algebraMap F B x))
        let unif := fun t:E v => t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0 ∨ x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g→ g.val∈W∧∀ t,unif t→
        let upper := fun (b:H v) (e:X) => ∀ i j,deg h i≤deg h j→
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
        ∃ (z:J→ kˣ) (φ:H v→ ℂ),
          (∃ a b:L,let s := a.val.val * T u z * act g.val a.val.inv
            (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
          (∀ b e,upper b e→
            ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e)))∧
          ∀ b:H v,
            let reps := fun R:Finset (H v) =>
              (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
              ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
                ∃! y:↥R,y.val⁻¹ * a∈K v
            (∃ R,reps R)∧∀ R,reps R→
              (R.image (RestrictedProduct.mulSingle K v),∑ y∈R,φ y)∈Λ)

theorem pointwiseByQuotient (hlv : AdelicLevels) (hd : QuotientTests) : PointwiseInput := by
  classical
  unfold PointwiseInput
  unfold AdelicLevels at hlv
  unfold QuotientTests at hd
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff ss elliptic hv fin
  obtain ⟨H,K,hH,hK,Λ,data,places⟩ :=
    hd p l n r F k ι S w u D h G L ρ V σ τ hpl hn eq gm lm reg op fx equiv pinL pinG
      coc cont coeff ss hv fin
  obtain ⟨oc,J₀,pt,C₀,anti,oj,co,cover,_,compact,labels⟩ :=
    hlv p n r F S w D G V σ hn eq gm op (fun g => (equiv g).2.1) hv H K hH hK
  refine ⟨H,K,hH,hK,fun v => (oc v).1,Λ,?_,places⟩
  unfold QuotientData at data
  obtain ⟨D₀,od,gd,solve⟩ := data
  obtain ⟨lab,reps,T₀,S₀,labEq,right,left,rp,rt,roots⟩ := labels D₀ od
  obtain ⟨x₀,C₁,c₁,d,m,b,ec,finite⟩ :=
    solve J₀ pt C₀ lab reps T₀ anti oj co cover compact labEq rp rt
  unfold PointwiseData
  refine ⟨ℕ,inferInstance,D₀,J₀,lab,x₀,pt,C₁,c₁,d,reps,S₀,m,b,ec,od,gd,right,oj,co,cover,rp,
    fun _ p W => ⟨(roots p W).1,(roots p W).2.1⟩,?_⟩
  intro D' L' T N P' Y
  obtain ⟨k',fld,σ',f,z,avoid,unit,eig,rank,extra⟩ := finite D' L' T N P' Y
  let _ : Field k' := fld
  refine ⟨k',fld,σ',f,z,avoid,unit,fun a _ ha x _ => congrArg f (left a ha x),
    eig,rank,fun he => ⟨?_,(extra he).2⟩⟩
  intro p hp W hW x hx y _ hy
  obtain ⟨nz,van⟩ := (extra he).1 p hp x (hW hx)
  have mult := (((roots p W).2.2.2 x hx).2 y hy).2 k' f
  rw [van,mul_zero] at mult
  exact (mul_eq_zero.mp mult.2).resolve_left nz

theorem uniformByQuotient (hlv : AdelicLevels) (hd : QuotientTests) : UniformReciprocity :=
  uniformByPointwise (pointwiseByQuotient hlv hd)
#print axioms uniformByQuotient
end LiuGlobalTransfer
