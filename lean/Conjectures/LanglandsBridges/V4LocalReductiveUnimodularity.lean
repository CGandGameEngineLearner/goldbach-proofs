import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalHaar

theorem Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity : (by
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
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    ∀ v (g : H v),
      ((K v).map (MulAut.conj g).toMonoidHom).relIndex (K v) =
      ((K v).map (MulAut.conj g⁻¹).toMonoidHom).relIndex (K v)) := by
  intro p n r _ F _ _ _ _I _J _X _M _pair _ev _T _Z _coord _pin _model _B _Γ _P
    S w D G V σ _E _O _inc _desc _loc _eqs _deg _fix _hn hS hmd hσ_open hσ_G hcomap H K hH hK _hreg hK_oc v g
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  haveI : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  obtain ⟨m, b, L, instFD, instGal, e, Cmat, dFull, eFull,
    hb_li, hb_span_all, hσ_fix, he_L, he_sep, he_fix, he_eq,
    heFull_L, heFull_sep, heFull_fix, ⟨_, heFull_li, heFull_span⟩, _⟩ :=
    V4LRU.LocalAlgebra.exists_splitting_full_basis p n F S G σ hS hσ_open hσ_G
  letI : FiniteDimensional F L := instFD
  letI : IsGalois F L := instGal
  let Kg : Subgroup ↥(H v) := (K v).map (MulAut.conj g).toMonoidHom
  let Kgi : Subgroup ↥(H v) := (K v).map (MulAut.conj g⁻¹).toMonoidHom
  have hlocal :
      Nat.card (↥(K v) ⧸ ((K v) ⊓ Kg).subgroupOf (K v)) =
      Nat.card (↥Kg ⧸ ((K v) ⊓ Kg).subgroupOf Kg) :=
    V4LRU.LocalHaar.local_commensurable_at_v p n r F S w D G σ hS hmd hσ_open hσ_G m b hb_li
      hb_span_all L hσ_fix e he_L he_sep he_fix Cmat he_eq dFull eFull heFull_L heFull_sep
      heFull_fix heFull_li heFull_span v (V v) (hcomap v) (H v) (K v) (hH v) (hK v) (hK_oc v) g
  have hleft : Kg.relIndex (K v) = Nat.card (↥(K v) ⧸ ((K v) ⊓ Kg).subgroupOf (K v)) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
    have heq : Kg.subgroupOf (K v) = ((K v) ⊓ Kg).subgroupOf (K v) := by
      ext k; simp [Subgroup.mem_subgroupOf]
    rw [heq]
  have hright : Kgi.relIndex (K v) = Nat.card (↥Kg ⧸ ((K v) ⊓ Kg).subgroupOf Kg) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
    let eConj : ↥Kg ≃* ↥(K v) :=
      { toFun := fun x => ⟨g⁻¹ * x.val * g, by
          obtain ⟨k, hk, hkx⟩ := x.property
          rw [← hkx]
          simpa [MulAut.conj_apply, mul_assoc] using hk⟩
        invFun := fun k => ⟨g * k.val * g⁻¹, ⟨k.val, k.property, rfl⟩⟩
        left_inv := fun x => Subtype.ext (by simp [mul_assoc])
        right_inv := fun k => Subtype.ext (by simp [mul_assoc])
        map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
    have hmap : (((K v) ⊓ Kg).subgroupOf Kg).map eConj.toMonoidHom = Kgi.subgroupOf (K v) := by
      ext k; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx.1, by simp [eConj, mul_assoc]⟩
      · rintro ⟨k0, hk0, hk0_eq⟩
        have hval_k : g * k.val * g⁻¹ = k0 := by
          have h1 : g⁻¹ * k0 * g = k.val := by
            simpa [MulAut.conj_apply, mul_assoc] using hk0_eq
          rw [← h1]; simp [mul_assoc]
        refine ⟨⟨g * k.val * g⁻¹, ⟨k.val, k.property, rfl⟩⟩, ?_, Subtype.ext (by simp [eConj, mul_assoc])⟩
        exact ⟨hval_k ▸ hk0, ⟨k.val, k.property, rfl⟩⟩
    have hrel_to : ∀ a b : ↥Kg,
        (QuotientGroup.leftRel (((K v) ⊓ Kg).subgroupOf Kg)).r a b →
        (QuotientGroup.leftRel ((((K v) ⊓ Kg).subgroupOf Kg).map eConj.toMonoidHom)).r (eConj a) (eConj b) := by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      rw [← map_inv, ← map_mul]
      exact ⟨a⁻¹ * b, hab, rfl⟩
    have hrel_inv : ∀ a b : ↥(K v),
        (QuotientGroup.leftRel ((((K v) ⊓ Kg).subgroupOf Kg).map eConj.toMonoidHom)).r a b →
        (QuotientGroup.leftRel (((K v) ⊓ Kg).subgroupOf Kg)).r (eConj.symm a) (eConj.symm b) := by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      obtain ⟨x, hx, hxe⟩ := hab
      have hxb : a⁻¹ * b = eConj x := hxe.symm
      rw [← map_inv, ← map_mul, hxb, MulEquiv.symm_apply_apply]
      exact hx
    let qEquiv : (↥Kg ⧸ ((K v) ⊓ Kg).subgroupOf Kg) ≃
        (↥(K v) ⧸ (((K v) ⊓ Kg).subgroupOf Kg).map eConj.toMonoidHom) :=
      { toFun := Quotient.map' eConj hrel_to
        invFun := Quotient.map' eConj.symm hrel_inv
        left_inv := fun q => Quotient.inductionOn' q fun a =>
          congrArg (Quotient.mk _) (eConj.symm_apply_apply a)
        right_inv := fun q => Quotient.inductionOn' q fun a =>
          congrArg (Quotient.mk _) (eConj.apply_symm_apply a) }
    have hcard_e := Nat.card_congr qEquiv
    rw [hmap] at hcard_e
    exact hcard_e.symm
  rw [hleft, hright, hlocal]
