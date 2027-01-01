import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Place
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Model
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Sample

set_option maxHeartbeats 400000 in
theorem Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0 : ¬ (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (g: V.decompositionSubgroup F) (H: Subgroup (M E)ˣ) (K: Subgroup H) (t: E)
      (z z': J → kˣ) (φ ψ: H → ℂ),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let upper := fun (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x: V, V.valuation ((g⁻¹).val x.val - x.val ^ q) < 1) →
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    t∈base → t ≠ 0 → (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y) →
    (∀ x: H, ∃ b e, upper b e ∧ ∃ a∈K, x=b*a) →
    norm z φ → norm z' ψ →
    (∃ a: L, T u z' = a.val.val * T u z * act g.val a.val.inv) →
    ∃ χ : H → ℂ,
      (∀ b x y, x∈K → y∈K → χ (x*b*y) = χ b) ∧ χ 1 = 1 ∧
      (∀ b R, reps b R → ∀ x : H,
        (∑ y∈R, φ (x*y)) = χ b * φ x ∧ (∑ y∈R, ψ (x*y)) = χ b * ψ x) ∧
      ∀ a b R, reps b R → (∑ y∈R, χ (a*y)) = χ a * χ b) := by
  classical
  intro hyp
  obtain ⟨p,hp,F,inst,cp,v,dv,hfin,V,g,π,hV,hg,hπ,h0,hni,hv,hd⟩ := TS.place
  letI := inst
  obtain ⟨H,K,t,z,b,R,hH,hK,ht,ht0,hgen,hiwa,hz,hr,hn⟩ :=
    TS.sample v V π hV hπ h0 hni hv hd
  have hswap : TS.D.image Prod.swap = TS.D := by simp [TS.D]
  have hpos : ∀ a ∈ TS.D, (∑ i, a.1 i * TS.h i) ≠ 0 := by
    intro a ha
    rw [TS.D,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> norm_num [Fin.sum_univ_two,TS.h,TS.d]
  have claim := hyp p 2 2 F ℂ (RingEquiv.refl ℂ) v ∅ TS.w TS.w TS.D TS.h ⊤ ⊤ V 1 1
    (by decide) (fun x => ⟨fun _ _ hf => False.elim hf,fun _ => Subgroup.mem_top _⟩)
    (TS.modelGL (AlgebraicClosure F)) (by rw [hswap]; exact TS.modelGL ℂ) hpos
    (by simp) (fun _ _ => rfl)
    (fun _ => ⟨Iff.rfl,fun x hx => ⟨x,hx,fun _ _ => rfl⟩,fun x hx => ⟨x,hx,rfl⟩,
      fun _ _ => rfl, fun _ => rfl⟩)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    hV (fun _ _ => rfl) g H K t z z (fun _ => 1) (fun _ => 1) hg
    (fun x => ⟨fun hx => ⟨fun _ hf => False.elim hf,(hH x).mp hx⟩,fun hx => (hH x).mpr hx.2⟩)
    hK ht ht0 hgen hiwa (fun _ e _ _ _ => hz e) (fun _ e _ _ _ => hz e)
    (by
      refine ⟨1,?_⟩
      change _ = (1 : TS.M ℂ) * _ * 1
      rw [one_mul,mul_one])
  obtain ⟨χ,hi,hu,he,hm⟩ := claim
  exact TS.contradiction K b R hr hn χ hi hu (he b R hr 1).1 (hm 1 b R hr)
