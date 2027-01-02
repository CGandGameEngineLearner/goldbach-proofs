import Conjectures.LanglandsBridges.Assembly.LiuV4.GoodPlaces
-- Adapted from V4EquivariantRootModelIsomorphism.Interface and V4EquivariantRootModelIsomorphism.
noncomputable section
namespace PinEquivariant
open Orbit4 PinnedJet PinBundle MvPolynomial
variable {k Γ : Type} [Field k] [Group Γ] {n r : ℕ}
variable {G : Subgroup (Sq k n)ˣ} {w : Fin n → Xr r} {D : Finset (Xr r × Xr r)}
    {h : Xr r} {α : Γ →* LAut r} {σ : Γ →* Equiv.Perm (Fin n)}

theorem overField [IsAlgClosed k]
    (hg : Model G w D)
    (α : Γ →* LAut r) (σ : Γ →* Equiv.Perm (Fin n))
    (_hreg : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0)
    (hw : ∀ g i, w (σ g i) = α g (w i))
    (hh : ∀ g i, PinCheck.dot (w (σ g i)) h = PinCheck.dot (w i) h)
    (hn : ∀ g, ∀ x ∈ G, ∃ y ∈ G, y.val = act (σ g) x.val)
    (hst : ∀ d ∈ PinHeight.chosen D h, ∀ t, pinning G w d.1 t →
      ∀ g, α g d.1 = d.1 → act (σ g) t = t) :
    let Δ := (PinHeight.chosen D h).image Prod.fst
    (∀ g x, x ∈ Δ → α g x ∈ Δ) ∧
    ∃ P : Xr r → Sq k n, (∀ x ∈ Δ, pinning G w x (P x)) ∧
      ∀ g, ∃ e : G →* G, (∀ x : G, (e x).val.val = act (σ g) x.val.val) ∧
        PinOpen.Realizes w Δ P (α g) e := by
  classical
  let Δ := simples D h
  have hd : ∀ g x, x ∈ Δ → α g x ∈ Δ := simple_act hg hw hh hn
  have pick (x : Xr r) : ∃ t : Sq k n, x ∈ Δ →
      pinning G w x t := by
    by_cases hx : x ∈ Δ
    · obtain ⟨⟨b,hb⟩,_⟩ := simple_iff.mp hx
      obtain ⟨⟨_,hex⟩,_⟩ := (hg.2.2.2.2.2.2 x b).mp (Finset.mem_filter.mp hb).1
      obtain ⟨t,ht⟩ := hex
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0, fun hmem => (hx hmem).elim⟩
  choose Q hQ using pick
  have stab (x) (hx : x ∈ Δ) (g : Γ) (he : α g x = x) : act (σ g) (Q x) = Q x := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact hst u hu _ (hQ _ hx) g he
  obtain ⟨f,rep,hf,mem,heq⟩ := equivariance_of_stabilizer α σ Δ Q hd stab
  let P := fun x => act (σ (f x)) (Q (rep x))
  refine ⟨hd,P,?_,?_⟩
  · intro x hx
    have hp := pin_act (hw (f x)) (hn (f x)) (hQ _ (mem x hx))
    rw [hf] at hp
    exact hp
  · intro g
    exact realize_perm (hw g) (hn g) (heq g)

end PinEquivariant
end

open TwoPins PinBundle PinnedJet Orbit4

set_option maxHeartbeats 1600000 in
theorem LiuGlobalTransfer.dualIso : (by
  classical
  exact
  ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B]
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
    (∀ g:(M n)ˣ,(∀ f,van f→ MvPolynomial.eval (pt g) f=0)→ g∈G) ∧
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
    (∀ i:Z m,∃ f:MvPolynomial (Z n) B,∀ x:G,
      pt (e x).val i=MvPolynomial.eval (pt x.val) f) ∧
    (∀ i:Z n,∃ f:MvPolynomial (Z m) B,∀ y:H,
      pt (e.symm y).val i=MvPolynomial.eval (pt y.val) f)) := by
  classical
  intro r B fld alg Γ grp J X pair ev I M Z T coord pt act D h α pos simple model reg
    n m G H w u σ τ _ _ hg hh
  obtain ⟨ig,irG,ng,gw,gt,gc,gd,hw,hw',hn,hst⟩ := hg
  obtain ⟨ih,irH,nh,uu,ut,uc,ud,hu,hu',hm,hst'⟩ := hh
  have mg : Model G w D := ⟨irG,ig,ng,gw,gt,gc,gd⟩
  have mh : Model H u D := ⟨irH,ih,nh,uu,ut,uc,ud⟩
  obtain ⟨hmv,a,ha,sa⟩ :=
    PinEquivariant.overField mg α σ reg hw hw' hn (by
      intro x hx
      apply hst x
      simp only [PinHeight.chosen,Finset.mem_filter] at hx
      simpa only [simple,pos,Finset.mem_filter,PinCheck.dot,pair] using hx)
  obtain ⟨_,b,hb,sb⟩ :=
    PinEquivariant.overField mh α τ reg hu hu' hm (by
      intro x hx
      apply hst' x
      simp only [PinHeight.chosen,Finset.mem_filter] at hx
      simpa only [simple,pos,Finset.mem_filter,PinCheck.dot,pair] using hx)
  obtain ⟨rg,f,hf⟩  := TwoPins.build mg mh h reg ha hb
  obtain ⟨rh,g,hg⟩  := TwoPins.build mh mg h reg hb ha
  let e : G ≃* H := { f with invFun := g, left_inv  := TwoPins.inverse rg hf hg,
                              right_inv  := TwoPins.inverse rh hg hf }
  obtain ⟨P,hP,_⟩ := hf.2
  obtain ⟨Q,hQ,_⟩ := hg.2
  refine ⟨e,(fun t x hx => hf.1 x t hx),?_,fun i => ⟨P i,fun x => (hP x i).symm⟩,
    fun j => ⟨Q j,fun z => (hQ z j).symm⟩⟩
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

#print axioms LiuGlobalTransfer.dualIso
