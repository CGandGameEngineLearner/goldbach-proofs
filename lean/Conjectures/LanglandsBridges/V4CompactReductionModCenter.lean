import Mathlib
import Conjectures.LanglandsBridges.V4OnePlaceSiegelCover
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction

open Filter
namespace JanSiegel

lemma upward {α : Type*} (F : Ultrafilter α) (w : α → ℤ) :
    ∀ᶠ a in F, ∀ᶠ b in F, w a < w b → ∀ m : ℕ, ∀ᶠ c in F, (m : ℤ) ≤ w c := by
  classical
  by_cases hu : ∀ m : ℕ, ∀ᶠ c in F, (m : ℤ) ≤ w c
  · exact Eventually.of_forall fun a => Eventually.of_forall fun b _ => hu
  by_cases e : ∃ n, ∀ᶠ a in F, w a = n
  · obtain ⟨n,hw⟩ := e
    filter_upwards [hw] with a ea
    filter_upwards [hw] with b eb
    omega
  obtain ⟨m,hm⟩ := not_forall.mp hu
  have up : ∀ᶠ c in F, w c < m :=
    (Ultrafilter.eventually_or.mp (Eventually.of_forall fun c => le_or_gt (m:ℤ) (w c))).resolve_left hm
  refine Eventually.of_forall fun a => ?_
  have q : ∀ᶠ b in F, w b ≤ w a ∨ w a < w b := Eventually.of_forall fun b => le_or_gt _ _
  rcases Ultrafilter.eventually_or.mp q with z|z
  · filter_upwards [z] with b hb
    omega
  exfalso
  have f : ∀ᶠ b in F, ∃ n ∈ Set.Ioo (w a) (m:ℤ), w b = n := by
    filter_upwards [z,up] with b u v
    exact ⟨_,⟨u,v⟩,rfl⟩
  obtain ⟨n,_,e'⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Ioo _ _)).mp f
  exact e ⟨n,e'⟩

theorem escape {α I : Type*} [Finite I] [Infinite α] (w : α → I → ℤ) :
    ∃ a b, a ≠ b ∧ ∀ m : ℕ, ∃ c, ∀ i j, w b j - w a j < w b i - w a i →
        (m:ℤ) ≤ w c i - w c j := by
  classical
  let F := Ultrafilter.of (cofinite : Filter α)
  have a : ∀ᶠ x in F, ∀ i j, ∀ᶠ y in F, w x i - w x j < w y i - w y j →
      ∀ m : ℕ, ∀ᶠ z in F, (m:ℤ) ≤ w z i - w z j := by
    apply eventually_all.mpr
    exact fun i => eventually_all.mpr fun j => upward F (fun x => w x i - w x j)
  obtain ⟨x,hx⟩ := a.exists
  have hne : ∀ᶠ y in F, x ≠ y := by
    exact ((eventually_cofinite_ne x).filter_mono (Ultrafilter.of_le cofinite)).mono fun _ a => Ne.symm a
  obtain ⟨y,neq,hy⟩ := (hne.and (eventually_all.mpr fun i => eventually_all.mpr (hx i))).exists
  refine ⟨x,y,neq,fun m => ?_⟩
  apply Eventually.exists (f := (F : Filter α))
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    if h : w y j - w x j < w y i - w x i then (hy i j (by omega) m).mono (fun _ v _ => v)
    else Eventually.of_forall (fun _ h' => (h h').elim)
end JanSiegel



lemma JanSiegel.push {G : Type*} [Group G] (Q L : Subgroup G) (q : G) (hq : q ∈ Q)
    (z : Subgroup.center G) (t y : G) (M : G → Prop)
    (h : ∀ v, M v → ∃ d ∈ Q, M d ∧ ∃ j ∈ L, v * (t*y) = d * (t*y) * j) :
    ∀ u, M (q⁻¹*u*(q⁻¹)⁻¹) →
      ∃ δ ∈ Q, M (q⁻¹*δ*(q⁻¹)⁻¹) ∧ ∃ j ∈ L, u*(q*z.val*t*y) = δ*(q*z.val*t*y)*j := by
  intro u hu
  rw [inv_inv] at hu
  obtain ⟨d,hd,nd,j,hj,h⟩ := h _ hu
  refine ⟨q*d*q⁻¹,Q.mul_mem (Q.mul_mem hq hd) (Q.inv_mem hq),?_,j,hj,?_⟩
  · convert nd using 1
    group
  have cz := Subgroup.mem_center_iff.mp z.property
  rw [cz q]
  calc
    _ = z.val*q*((q⁻¹*u*q)*(t*y)) := by
      rw [← mul_assoc _ _ y,← mul_assoc _ _ t,← mul_assoc u z.val,cz u]; group
    _ = _ := by
      rw [h,← mul_assoc (q*d*q⁻¹) _ y,← mul_assoc _ _ t,← mul_assoc _ z.val,cz (q*d*q⁻¹)]
      group

lemma JanSiegel.join {A : Type*} [Group A] (Q : Subgroup A) (J C : Set A)
    (q : A) (hq : q ∈ Q) (z : Subgroup.center A) (t y : A) (ht : t ∈ J) (hy : y ∈ C) :
    ∃ v∈Q, ∃ a : Subgroup.center A, ∃ u∈Set.image2 (· * ·) J C, q*z.val*t*y=v*a.val*u :=
  ⟨q,hq,z,t*y,⟨t,ht,y,hy,rfl⟩,mul_assoc _ _ _⟩

set_option maxHeartbeats 4000000 in

theorem Conjectures.LanglandsBridges.V4CompactReductionModCenter : (by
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
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    ∀ Q : Subgroup A, (∀ x, x∈Q ↔ rat x) → DiscreteTopology Q →
    let B₂ := B₁ × ↥Q
    let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
    ∀ L : Subgroup A, IsOpen (L : Set A) →
      ∃ C : Set A, IsCompact C ∧ ∀ x : A,
        (∃ q∈Q, ∃ a : Subgroup.center A, ∃ y∈C, x=q*a.val*y) ∨
        ∃ b : B₂, ∀ u, U b u →
          ∃ δ∈Q, U b δ ∧ ∃ j∈L, u*x=δ*x*j) := by
  classical
  intro p n r hp F hF hA hff I J X M pair ev T Z coord pin model B Γ P
  intro S w D G V σ E O inc desc loc eqs deg fix hn hG hmodel hopen act vcom
  intro H K A rat rad hH hK B₁ N reg kk Q hQ dq B₂ U L hL
  letI : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨fun v => (kk v).1⟩
  obtain ⟨v₀,s,hs,R,fixR,rinj,C,hC,hrep⟩ :=
    Conjectures.LanglandsBridges.V4OnePlaceSiegelCover p n r F S w D G V σ hn hG hmodel hopen act vcom H K hH hK reg kk Q hQ dq
  let step := fun (a : X) (t : A) =>
      (∀ v, v ≠ v₀ → t v = 1) ∧
      (t v₀).val.val = Matrix.diagonal (fun i : I =>
        inc v₀ (algebraMap F B (↑(s ^ (-(deg a i))) : F)))
  let good := fun (a : X) => ∃ b : B₁, ∀ t : A, step a t → ∀ y ∈ C, ∀ u, N b u →
      ∃ δ ∈ Q, N b δ ∧ ∃ j ∈ L, u*(t*y) = δ*(t*y)*j
  let bad := {a ∈ R | ¬good a}
  have hbad : bad.Finite := by
    by_contra inf
    let : Infinite bad := Set.Infinite.to_subtype inf
    obtain ⟨x,y,ne,large⟩ := JanSiegel.escape (fun a : bad => deg a.val)
    have sub (d : X) : pair d (y.val - x.val) = pair d y.val - pair d x.val := by
      simp [pair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    have fx : fix (y.val - x.val) := by
      intro g i
      change pair _ _ = pair _ _
      rw [sub,sub]
      exact congrArg₂ (· - ·) (fixR y y.property.1 g i) (fixR x x.property.1 g i)
    have nz : ∃ d ∈ D, pair d.1 (y.val - x.val) ≠ 0 := by
      by_contra! same
      apply ne
      apply Subtype.ext
      apply rinj x.property.1 y.property.1
      funext d
      exact (sub_eq_zero.mp ((sub d.val.1).symm.trans (same d d.property))).symm
    let b : B₁ := ⟨_,fx,nz⟩
    obtain ⟨m,hm⟩ := Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction p n r F S w D G V σ hn hG hmodel hopen act vcom
      H K hH hK reg kk Q hQ dq v₀ s hs L hL C hC b
    obtain ⟨a,ha⟩ := large m
    apply a.property.2
    refine ⟨b, hm a (fixR a a.property.1) ?_⟩
    intro i j ij
    apply ha i j
    change pair (w j) (y.val-x.val) < pair (w i) (y.val-x.val) at ij
    rw [sub,sub] at ij
    exact ij
  have ht : ∀ a : X, ({t | step a t} : Set A).Subsingleton := by
    intro a t t1 u u1
    apply RestrictedProduct.ext
    intro v
    by_cases e : v = v₀
    · subst v
      exact Subtype.ext (Units.ext (t1.2.trans u1.2.symm))
    exact (t1.1 v e).trans (u1.1 v e).symm
  let J₀ := ⋃ a ∈ bad, {t : A | step a t}
  have Jfin : J₀.Finite := hbad.biUnion fun a _ => (ht a).finite
  refine ⟨Set.image2 (· * ·) J₀ C, Jfin.isCompact.mul hC,?_⟩
  intro x
  obtain ⟨q,hq,z,a,ha,t,ht,y,hy,rfl⟩ := hrep x
  by_cases en : good a
  · right
    obtain ⟨b,hb⟩ := en
    refine ⟨(b,⟨q⁻¹,Q.inv_mem hq⟩),?_⟩
    exact JanSiegel.push Q L q hq z t y (N b) (hb t ht y hy)
  left
  exact JanSiegel.join Q J₀ C q hq z t y (Set.mem_iUnion₂.mpr ⟨a,⟨ha,en⟩,ht⟩) hy
