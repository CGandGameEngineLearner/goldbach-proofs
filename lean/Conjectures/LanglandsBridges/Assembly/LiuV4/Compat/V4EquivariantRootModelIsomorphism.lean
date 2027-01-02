-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 7a8857776dd3b9541f2467c927efe12c17c08b7c.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.AcrossIso
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.IntegralIso
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.Interface
namespace TwoPins
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle PinRigidity PinOpen FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {k : Type} [Field k] {n m l r : ℕ}
  {G : Subgroup (Sq k n)ˣ} {H : Subgroup (Sq k m)ˣ} {L : Subgroup (Sq k l)ˣ}
  {w : Fin n → Xr r} {v : Fin m → Xr r} {u : Fin l → Xr r}
  {Δ : Finset (Xr r)} {R : Finset (Xr r × Xr r)}
  {a : Xr r → Sq k n} {b : Xr r → Sq k m} {c : Xr r → Sq k l}
  {B C : LAut r} {f : G →* H} {g : H →* G}

theorem closed_int (ig : PinnedJet.integral G) (y : (Sq k n)ˣ)
    (hy : ∀ f : MP k n, (∀ x ∈ G, eval (point x) f = 0) → eval (point y) f = 0) :
    y ∈ G := by
  obtain ⟨S,he⟩ := ig
  apply (he y).mpr
  intro f hf
  have h := hy (MvPolynomial.map (Int.castRingHom k) f) (by
    intro x hx
    rw [eval_map]
    exact (he x).mp hx f hf)
  rwa [eval_map] at h

theorem build [IsAlgClosed k]
    (hG : Model G w R) (hH : Model H v R)
    (h : Xr r) (hr : ∀ x ∈ R, PinCheck.dot x.1 h ≠ 0)
    (ha : ∀ x ∈ (PinHeight.chosen R h).image Prod.fst, pinning G w x (a x))
    (hb : ∀ x ∈ (PinHeight.chosen R h).image Prod.fst, pinning H v x (b x)) :
    let D := (PinHeight.chosen R h).image Prod.fst
    Rigid G w D a ∧ ∃ e : G →* H, Maps w v D a b 1 e := by
  classical
  let D := (PinHeight.chosen R h).image Prod.fst
  obtain ⟨T,ht⟩ := PinLines.torus hG
  obtain ⟨S,hs⟩ := PinLines.torus hH
  have hr1 := (PinHeight.primary hG ht h hr).1
  have hr2 := (PinHeight.primary hH hs h hr).1
  have e1 := PinExtreme.primary_iff hG ht h hr
  have e2 := PinExtreme.primary_iff hH hs h hr
  have pick (x : Xr r) : ∃ y, x ∈ D → (x,y) ∈ R := by
    by_cases hx : x ∈ D
    · obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      simp only [PinHeight.chosen,Finset.mem_filter] at hu
      exact ⟨j,fun _ => hu.1.1⟩
    · exact ⟨0,fun hv => False.elim (hx hv)⟩
  choose d hd using pick
  obtain ⟨U,V,hp⟩ := PinFlag.family hG ht d hd a ha
  obtain ⟨Y,Z,hq⟩ := PinFlag.family hH hs d hd b hb
  obtain ⟨e,P,hP,hT,hU,_⟩ := IsoPair.across hG ht hH hs hr1 hr2 e1 e2 hd hp hq
  refine ⟨rigidity ha ?_,e,(fun x t => hT t x),P,hP,?_⟩
  · exact ⟨U,V,fun x => PinFlag.coroot T (d x),fun x hx => (hp x hx).data,
      PinDense.density hG ht ⟨_,hr1,fun x => (e1 x).mpr⟩ hp⟩
  · intro x hx
    exact jet_curve (hp x hx).data.pos.zero (hp x hx).data.start (hq x hx).data.start P
      (fun s i => by rw [hP,hU x hx])

end
end TwoPins

open TwoPins PinBundle PinnedJet Orbit4

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism : (by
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
      pt (e.symm y).val i=MvPolynomial.eval₂ (Int.castRingHom B) (pt y.val) f)) := by
  classical
  intro p r prime B fld alg ch Γ grp J X pair ev I M Z T coord pt act D h α pos simple model reg
    n m G H w u σ τ _ _ hg hh
  obtain ⟨ig,irG,ng,gw,gt,gc,gd,hw,hw',hn,hst⟩ := hg
  obtain ⟨ih,irH,nh,uu,ut,uc,ud,hu,hu',hm,hst'⟩ := hh
  have mg : Model G w D := ⟨irG,closed_int ig,ng,gw,gt,gc,gd⟩
  have mh : Model H u D := ⟨irH,closed_int ih,nh,uu,ut,uc,ud⟩
  obtain ⟨hmv,a,ha,hfa,sa⟩ :=
    PinEquivariant.equivariant p mg ig α σ reg hw hw' hn (by
      intro x hx
      apply hst x
      simp only [PinHeight.chosen,Finset.mem_filter] at hx
      simpa only [simple,pos,Finset.mem_filter,PinCheck.dot,pair] using hx)
  obtain ⟨_,b,hb,hfb,sb⟩ :=
    PinEquivariant.equivariant p mh ih α τ reg hu hu' hm (by
      intro x hx
      apply hst' x
      simp only [PinHeight.chosen,Finset.mem_filter] at hx
      simpa only [simple,pos,Finset.mem_filter,PinCheck.dot,pair] using hx)
  obtain ⟨rg,f,hf⟩  := TwoPins.build mg mh h reg ha hb
  obtain ⟨rh,g,hg⟩  := TwoPins.build mh mg h reg hb ha
  let e : G ≃* H := { f with invFun := g, left_inv  := TwoPins.inverse rg hf hg,
                              right_inv  := TwoPins.inverse rh hg hf }
  refine ⟨e,(fun t x hx => hf.1 x t hx),?_,integralize p ig ih rg rh hfa hfb hf hg,
    integralize p ih ig rh rg hfb hfa hg hf⟩
  intro γ x y hxy
  obtain ⟨s,hs,rs⟩ := sa γ
  obtain ⟨s',_,rs'⟩ := sa γ⁻¹
  obtain ⟨t,ht,rt⟩ := sb γ
  rw [map_inv] at rs'
  have hin : ∀ z ∈ (PinHeight.chosen D h).image Prod.fst, (α γ)⁻¹ z ∈ (PinHeight.chosen D h).image Prod.fst := by
    rw [← map_inv]
    exact hmv γ⁻¹
  have hy : y = s x := Subtype.ext (Units.ext (hxy.trans (hs x).symm))
  rw [hy]
  change (f (s x)).val.val = _
  rw [TwoPins.equivariant (B := α γ) (s := s) (s' := s') (t := t) rg rh hf hg (hmv γ) hin rs rs' rt]
  exact ht (f x)
