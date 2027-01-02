import Conjectures.LanglandsBridges.Assembly.LiuV4.VerifyIso
namespace LiuGlobalTransfer
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
theorem twistedModels : (by
  classical
  exact
  ∀ (p r:ℕ) [Fact p.Prime] (B:Type) [Field B] [IsAlgClosed B] [CharP B p]
    (Γ:Type) [Group Γ],
  let J:=Fin r
  let X:=J→ ℤ
  let pair:=fun a b:X=>∑ i,a i * b i
  let ev:=fun (t:J→ Bˣ) (x:X)=>∏ i,t i ^ x i
  let I:=fun n:ℕ=>Fin n
  let M:=fun n:ℕ=>Matrix (I n) (I n) B
  let Z:=fun n:ℕ=>Bool × I n × I n
  let T:=fun {n:ℕ} (w:I n→ X) (t:J→ Bˣ) =>
    Matrix.diagonal fun i=>(ev t (w i)).val
  let coord:=fun {n:ℕ} (a b:M n) (i:Z n) =>
    if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pt:=fun {n:ℕ} (x:(M n)ˣ)=>coord x.val x.inv
  let act:=fun {n:ℕ} (s:Equiv.Perm (I n)) (x:M n)=>
    Matrix.of fun i j=>x (s⁻¹ i) (s⁻¹ j)
  ∀ (D:Finset (X × X)) (h:X) (α:Γ →* (X ≃ₗ[ℤ] X)),
  let pos:=D.filter fun d=>0 < pair d.1 h
  let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  let model:=fun {n:ℕ} (G:Subgroup (M n)ˣ) (w:I n→ X) (σ:Γ →* Equiv.Perm (I n)) =>
    let van:=fun f:MvPolynomial (Z n) B =>
      ∀ g∈G,MvPolynomial.eval (pt g) f=0
    let pin:=fun (a:X) (t:M n)=>t≠0 ∧
      (∀ i j,t i j≠0→ w i - w j=a) ∧
      ∀ f:MvPolynomial (Z n) B,van f →
        (MvPolynomial.eval₂ (Polynomial.C:B →+* Polynomial B)
          (fun i=>Polynomial.C (coord (1:M n) 1 i) +
          (Polynomial.X:Polynomial B) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let root:=fun a:X=>a≠0∧∃ A,pin a A
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ g,g∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt g) f=0) ∧
    (∀ f h,van (f*h)→ van f∨van h) ∧
    (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
    (∀ a:X,∃ e:I n→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
    (∀ t:J→ Bˣ,∃ g∈G,g.val=T w t) ∧
    (∀ g∈G,(∀ t:J→ Bˣ,Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
    (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
      ∃ g∈G,∀ t:J→ Bˣ,g.val * T w t * g.inv =
        T w (fun i=>t i / ev t a ^ b i))) ∧
    (∀ g i,w (σ g i)=α g (w i)) ∧
    (∀ g i,pair (w (σ g i)) h=pair (w i) h) ∧
    (∀ g,∀ x∈G,∃ y∈G,y.val=act (σ g) x.val) ∧
    (∀ d,simple d→∀ t,pin d.1 t→∀ g,α g d.1=d.1→act (σ g) t=t)
  (∀ d∈D,pair d.1 h≠0) →
  ∀ (n m:ℕ) (G:Subgroup (M n)ˣ) (H:Subgroup (M m)ˣ)
    (w:I n→ X) (u:I m→ X) (σ:Γ →* Equiv.Perm (I n)) (τ:Γ →* Equiv.Perm (I m)),
  0 < n → 0 < m → model G w σ → model H u τ →
  ∃ e:G ≃* H,
    (∀ t:J→ Bˣ,∀ x:G,x.val.val=T w t→(e x).val.val=T u t) ∧
    (∀ g,∀ x y:G,y.val.val=act (σ g) x.val.val→
      (e y).val.val=act (τ g) (e x).val.val) ∧
    (∀ i:Z m,∃ f:MvPolynomial (Z n) ℤ,∀ x:G,
      pt (e x).val i=MvPolynomial.eval₂ (Int.castRingHom B) (pt x.val) f) ∧
    (∀ i:Z n,∃ f:MvPolynomial (Z m) ℤ,∀ y:H,
      pt (e.symm y).val i=MvPolynomial.eval₂ (Int.castRingHom B) (pt y.val) f) ∧
    (∀ (x : G) (O : Subring B), (∀ i, pt x.val i ∈ O) ↔ ∀ j, pt (e x).val j ∈ O) ∧
    (∀ (g : Γ) (γ : B ≃+* B) (a x y : G),
      (∀ i j, (a⁻¹ * y * a).val.val (σ g i) (σ g j) = γ (x.val.val i j)) ↔
      (∀ i j, ((e a)⁻¹ * e y * e a).val.val (τ g i) (τ g j) = γ ((e x).val.val i j)))) := by
  classical
  intro p r hp B hb ac cp Γ gg J X pair ev I M Z T coord pt act D h α pos simple model
    reg n m G H w u σ τ hn hm gm hm'
  obtain ⟨e,tor,mv,fw,bw,integ,aut⟩ := integralModels p r B Γ D h α reg n m G H w u σ τ hn hm gm hm'
  refine ⟨e,tor,mv,fw,bw,integ,?_⟩
  intro g γ a x y
  have fieldEq {l : ℕ} (b c : (M l)ˣ) :
      (∀ i, pt c i = γ (pt b i)) ↔ ∀ i j, c.val i j = γ (b.val i j) := by
    refine ⟨fun h i j => h (true,i,j), fun ht => ?_⟩
    have he : c = Units.map γ.toRingHom.mapMatrix.toMonoidHom b := Units.ext (Matrix.ext ht)
    rw [he]
    rintro ⟨t,i,j⟩
    cases t <;> rfl
  have permEq {l : ℕ} (s : Equiv.Perm (I l)) (b c : M l) :
      (∀ i j, c (s i) (s j) = γ (b i j)) ↔
      ∀ i j, c i j = γ (act s b i j) := by
    constructor
    · intro ht i j
      simpa [act] using ht (s⁻¹ i) (s⁻¹ j)
    · intro ht i j
      simpa [act] using ht (s i) (s j)
  obtain ⟨z,hz,hact⟩ := gm.2.2.2.2.2.2.2.2.2.1 g x.val x.property
  let z' : G := ⟨z,hz⟩
  have hact' : (e z').val.val = act (τ g) (e x).val.val := mv g x z' hact
  have ha := aut γ z' (a⁻¹ * y * a)
  rw [fieldEq,fieldEq,map_mul,map_mul,map_inv] at ha
  rw [permEq,permEq,← hact,← hact']
  exact ha
#print axioms twistedModels
end LiuGlobalTransfer
