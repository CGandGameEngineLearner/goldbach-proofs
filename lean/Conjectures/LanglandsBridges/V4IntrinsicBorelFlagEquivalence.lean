import Mathlib
import Conjectures.LanglandsBridges.V4SplitBorelSeparableConjugacy

noncomputable section
namespace BorealDescent
open BorelModel MvPolynomial
variable {F : Type} [Field F] {m n : ℕ}
variable {H P : Subgroup (MU (B F) m)} {G Q : Subgroup (MU (B F) n)}
abbrev Γ (F : Type) [Field F] := B F ≃ₐ[F] B F

def Over (F : Type) [Field F] (P : Subgroup (MU (B F) m)) :=
  ∀ f, Van P f → f ∈ Ideal.span {q | Van P q ∧
    ∃ a : MvPolynomial (Z m) F, MvPolynomial.map (algebraMap F (B F)) a = q}

def Rational (P : Subgroup (MU (B F) m)) :=
  ∀ g : Γ F, ∀ x ∈ P, mov g.toRingEquiv.toRingHom x ∈ P

lemma over_sep (h : Over F P) : DefOver (BorelModel.Sep F) P := by
  intro f hf
  refine Ideal.span_mono ?_ (h f hf)
  rintro _ ⟨hq,a,rfl⟩
  refine ⟨hq,fun i => ?_⟩
  rw [coeff_map]
  exact (separableClosure F (B F)).algebraMap_mem _

lemma over_rat (hc : Cl P) (h : Over F P) : Rational P := by
  intro g x hx
  apply hc
  intro f hf
  let s := g.toRingEquiv.toRingHom
  change f ∈ RingHom.ker (eval (pt (mov s x)))
  refine Ideal.span_le.mpr ?_ (h f hf)
  rintro _ ⟨hq,a,rfl⟩
  have eq : s.comp (algebraMap F (B F)) = algebraMap F (B F) :=
    RingHom.ext fun z => g.commutes z
  have e := poly_mov s x (MvPolynomial.map (algebraMap F (B F)) a)
  rw [map_map,eq,hq x hx,map_zero] at e
  exact e

lemma fixed_base (x : B F) (hx : x ∈ BorelModel.Sep F) (h : ∀ g : Γ F,g x = x) :
    x ∈ (⊥ : IntermediateField F (B F)).toSubfield := by
  let E := separableClosure F (B F)
  let a : E := ⟨x,hx⟩
  have ha : a ∈ (⊥ : IntermediateField F E) := by
    rw [InfiniteGalois.mem_bot_iff_fixed]
    intro g
    apply (algebraMap E (B F)).injective
    rw [← AlgEquiv.liftNormal_commutes]
    exact h (g.liftNormal (B F))
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp ha
  exact IntermediateField.mem_bot.mpr ⟨b,by
    rw [IsScalarTower.algebraMap_apply F E (B F),hb]
    rfl⟩

lemma descends (hs : DefOver (BorelModel.Sep F) P) (h : Rational P) : Over F P := by
  let K := (⊥ : IntermediateField F (B F)).toSubfield
  intro f hf
  refine Ideal.span_le.mpr ?_ (hs _ hf)
  rintro q ⟨hq,ha⟩
  have h₁ : q ∈ Ideal.span {r | Van P r ∧ Allowed K r} := by
    refine descend (BorelModel.Sep F) K (fun g : Γ F => g.toRingEquiv) ?_ (fun g => h g.symm)
      (fun x hx he => fixed_base x hx he) q hq ha
    intro g x hx
    change IsSeparable F (g x)
    exact (isSeparable_map_iff g.toAlgHom g.injective).mpr hx
  refine Ideal.span_mono ?_ h₁
  rintro r ⟨hr,hr'⟩
  refine ⟨hr,mem_range_map_iff_coeffs_subset.mpr ?_⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hz
  exact IntermediateField.mem_bot.mp (hr' i)

def Acts (e : H ≃* G) (tw : Γ F → Mat (B F) n → Mat (B F) n) :=
  ∀ g : Γ F, ∀ x : H, ∃ y : H,
    (∀ i j,y.val.val i j = g (x.val.val i j)) ∧ (e y).val.val = tw g (e x).val.val

lemma lifted {e : H ≃* G} {tw : Γ F → Mat (B F) n → Mat (B F) n}
    (act : Acts e tw) (g : Γ F) (x : H) :
    ∃ y : H, y.val = mov g.toRingEquiv.toRingHom x.val ∧
      (e y).val.val = tw g (e x).val.val := by
  obtain ⟨y,hy,he⟩ := act g x
  exact ⟨y,Units.ext (Matrix.ext hy),he⟩

lemma rat_flag {e : H ≃* G} {tw : Γ F → Mat (B F) n → Mat (B F) n}
    (act : Acts e tw) (hp : P ≤ H) (flag : Mat (B F) n → Prop)
    (hh : ∀ x : H,x.val ∈ P ↔ flag (e x).val.val) :
    Rational P ↔ ∀ g : Γ F,∀ x ∈ G,flag x.val ↔ flag (tw g x.val) := by
  constructor
  · intro h g b hb
    obtain ⟨x,he⟩ := e.surjective ⟨b,hb⟩
    have ex : (e x).val.val = b.val := congrArg (fun z : G => z.val.val) he
    obtain ⟨y,hy,hey⟩ := lifted act g x
    rw [←ex,←hey,←hh,←hh]
    constructor
    · intro hx
      rw [hy]
      exact h g x.val hx
    · intro hy'
      have eq : mov g.symm.toRingEquiv.toRingHom y.val = x.val := by
        rw [hy]
        exact Units.ext (Matrix.ext fun i j => g.symm_apply_apply (x.val.val i j))
      rw [←eq]
      exact h g.symm _ hy'
  · intro h g x hx
    obtain ⟨y,hy,hey⟩ := lifted act g ⟨x,hp hx⟩
    change mov g.toRingEquiv.toRingHom (⟨x,hp hx⟩ : H).val ∈ P
    rw [←hy,hh,hey,← h g _ (e ⟨x,hp hx⟩).property]
    exact (hh ⟨x,hp hx⟩).mp hx

end BorealDescent
end


open BorealDescent
set_option maxRecDepth 5200 in
set_option maxHeartbeats 2700000 in
theorem Conjectures.LanglandsBridges.V4IntrinsicBorelFlagEquivalence : (by
  classical
  exact
    ∀ (p m:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ (H:Subgroup (M B m)ˣ),
    let van:=fun f:MvPolynomial (Z m) B=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    (∀ x:(M B m)ˣ,(∀ f,van f→MvPolynomial.eval (pt x) f=0)→x∈H) →
    (∀ f g,van (f*g)→van f∨van g) →
    (∀ N:Subgroup H,N.Normal→(∀ x∈N,(x.val.val-1)^m=0)→N=⊥) →
    (∀ f,van f→f∈Ideal.span {q | van q ∧ ∃ a:MvPolynomial (Z m) F,
      MvPolynomial.map (algebraMap F B) a=q}) →
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∀ (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 h≠0) →
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) →
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) →
    (∀ g:Γ,β g h=h) →
    Set.Finite (Set.range α) ∧ IsOpen (α.ker:Set Γ) →
    let pos:=D.filter fun d=>0 < pair d.1 h
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ) (σ:Γ →* Equiv.Perm (Fin n)),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let poly:=fun {u v:ℕ} {A:Subgroup (M B u)ˣ} {C:Subgroup (M B v)ˣ} (e:A ≃* C)=>
      ∀ i:Z v,∃ f:MvPolynomial (Z u) B,(∀ j,IsSeparable F (f.coeff j)) ∧
        ∀ x:A,MvPolynomial.eval (pt x.val) f=pt (e x).val i
    ∀ (e:H ≃* G) (d:Γ→G),
    let tw:=fun (g:Γ) (x:M B n)=>(d g).val.val *
      (Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    poly e → poly e.symm → IsLocallyConstant d →
    (∀ g,∀ x:H,∃ y:H,(∀ i j,y.val.val i j=g (x.val.val i j)) ∧
      (e y).val.val=tw g (e x).val.val) →
    (∀ g x,x∈G→(∀ i j,IsSeparable F (x.val i j))→∀ i j,IsSeparable F (tw g x.val i j)) →
    (∀ g k x,x∈G→tw (g*k) x.val=tw g (tw k x.val))
    → let deg:=fun i=>pair (w i) h
    let flag:=fun (c:G) (x:M B n)=>∀ i j,deg i < deg j → (c.val.inv*x*c.val) i j=0
    let zeroes:=fun (A:Subgroup (M B m)ˣ) (f:MvPolynomial (Z m) B)=>
      ∀ x∈A,MvPolynomial.eval (pt x) f=0
    let candidate:=fun (A:Subgroup (M B m)ˣ)=>A ≤ H ∧ IsSolvable A ∧
      (∀ x:(M B m)ˣ,(∀ f,zeroes A f → MvPolynomial.eval (pt x) f=0) → x∈A) ∧
      ∀ f g,zeroes A (f*g) → zeroes A f ∨ zeroes A g
    ∀ P:Subgroup (M B m)ˣ,P ≤ H →
    ((candidate P ∧ (∀ A,candidate A → P ≤ A → A=P) ∧
      (∀ f,zeroes P f → f∈Ideal.span {q | zeroes P q ∧ ∃ a:MvPolynomial (Z m) F,
        MvPolynomial.map (algebraMap F B) a=q})) ↔
    (∃ c:G,(∀ i j,IsSeparable F (c.val.val i j)) ∧
      (∀ x:H,x.val∈P ↔ flag c (e x).val.val) ∧
      ∀ g:Γ,∀ x∈G,flag c x.val ↔ flag c (tw g x.val)))) := by
  classical
  intro p m _ F _ _ _ B Γ M Z coord pt H van hH _ _ hD
    r J X pair D h₁ h₂ h₃ h₄ ev T pin model h α β hr _ _ _ _ pos simple
    n w G σ hn hg hi _ _ _ _ poly e d tw he he' _ act _ _
    deg flag zeroes candidate P hp
  obtain ⟨Q,hm⟩ := BorelModel.match_exists e hp
  have pe : BorelModel.Poly (BorelModel.Sep F) e := he
  have pr : BorelModel.Poly (BorelModel.Sep F) e.symm := he'
  have closed : BorelModel.Cl G := hg.2.1
  have eq := Conjectures.LanglandsBridges.V4SplitBorelSeparableConjugacy
    F r D h₁ h₂ h₃ h₄ h hr n w G hn hg hi Q hm.hq
  constructor
  · rintro ⟨cp,mp,dp⟩
    have mQ := hm.maxS pe pr hH closed ⟨cp,mp⟩
    have dg : BorelModel.DefOver (BorelModel.Sep F) G :=
      GeomBorel.sep_unif (GeomBorel.int_unif hi)
    have dq := hm.defOver pe pr dg (over_sep (P:=P) dp)
    obtain ⟨c,hc,hq⟩ := eq.mp ⟨mQ,dq⟩
    have hpe : ∀ x : H, x.val ∈ P ↔ flag c (e x).val.val :=
      fun x => (hm.iff x).trans (hq (e x))
    refine ⟨c,hc,hpe,?_⟩
    exact (rat_flag (e:=e) (tw:=tw) act hp (flag c) hpe).mp
      (over_rat cp.2.2.1 dp)
  · rintro ⟨c,hc,hpe,hact⟩
    have hq : ∀ x : G,x.val ∈ Q ↔ flag c x.val.val := by
      intro x
      obtain ⟨z,rfl⟩ := e.surjective x
      exact (hm.iff z).symm.trans (hpe z)
    obtain ⟨mq,dq⟩ := eq.mpr ⟨c,hc,hq⟩
    have mp := hm.symm.maxS pr pe closed hH mq
    have dp := hm.symm.defOver pr pe (over_sep (P:=H) hD) dq
    exact ⟨mp.1,mp.2,descends dp ((rat_flag (e:=e) (tw:=tw) act hp (flag c) hpe).mpr hact)⟩

