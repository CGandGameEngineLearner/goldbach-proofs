-- Adapted from community proof Conjectures.LanglandsBridges.V4ChevalleyCentralQuotientReduction.
-- Source revision d0c6131b52d870a2f0a635b560b87052ed12d9b2, original SHA256 59f933f1ae752a11742ac1e3929be02d0368c8cc41ef4b4b9f2f97a412abe2df.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4IntegralCurvesRootRealization
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4SplitBorelSeparableConjugacy


namespace IntegralQuotient91

open BorelModel MvPolynomial
open scoped Classical

variable {B : Type} [Field B] {ι : Type}


lemma perfectPrime (K : Type) [Field K] : PerfectField (⊥ : Subfield K) := by
  let F := (⊥ : Subfield K)
  obtain ⟨p,hp⟩ := ExpChar.exists F
  have : PerfectRing F p := PerfectRing.ofSurjective F p (by
    intro x
    refine ⟨x, ?_⟩
    have hx : x.val ∈ (⊥ : Subfield F).map F.subtype := by
      rw [Subfield.map_bot]
      exact x.property
    obtain ⟨y, hy, he⟩ := hx
    have hy' : y = x := Subtype.ext he
    rw [← hy']
    exact RingHom.mem_eqLocusField.mp
      (show y ∈ (frobenius F p).eqLocusField (RingHom.id F) from (show (⊥ : Subfield F) ≤ (frobenius F p).eqLocusField (RingHom.id F) from bot_le) hy))
  exact PerfectRing.toPerfectField F p

lemma rational {x : B} (h : x ∈ (⊥ : Subfield B)) :
    ∃ a b : ℤ, (b:B) ≠ 0 ∧ (b:B) * x = (a:B) := by
  rw [← Subfield.closure_empty, Subfield.mem_closure_iff, Subring.closure_empty] at h
  obtain ⟨y,hy,z,hz,rfl⟩ := h
  obtain ⟨a,rfl⟩ := Subring.mem_bot.mp hy
  obtain ⟨b,rfl⟩ := Subring.mem_bot.mp hz
  by_cases hb : (b:B)=0
  · exact ⟨0,1,by simp,by simp [hb]⟩
  exact ⟨a,b,hb,mul_div_cancel₀ _ hb⟩

lemma liftPolynomial (f : MvPolynomial ι B) (hf : ∀ i, f.coeff i ∈ (⊥ : Subfield B)) :
    ∃ (d : ℤ) (q : MvPolynomial ι ℤ), (d:B) ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom B) q = C (d:B) * f := by
  rw [f.as_sum]
  generalize f.support = S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,by simp,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨d,q,hd,hq⟩ := ih
    obtain ⟨a,b,hb,ha⟩ := rational (hf j)
    refine ⟨d*b, C d * monomial j a + C b * q, by rw [Int.cast_mul]; exact mul_ne_zero hd hb, ?_⟩
    rw [Finset.sum_insert hj, map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
      MvPolynomial.map_monomial, hq, Int.cast_mul]
    simp only [Int.coe_castRingHom, ← ha, ← C_mul_monomial, map_mul]
    ring


variable {n : ℕ} {H : Subgroup (MU B n)}

theorem equations [IsAlgClosed B] (hint : ∀ x : B, IsIntegral (⊥ : Subfield B) x)
    (hc : Cl H)
    (stab : ∀ g : B ≃+* B, ∀ x ∈ H, mov g.toRingHom x ∈ H) :
    ∃ S : Finset (MvPolynomial (Z n) ℤ), ∀ x : MU B n,
      x ∈ H ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f = 0 := by
  let F := (⊥ : Subfield B)
  have : PerfectField F := perfectPrime B
  have : Algebra.IsIntegral F B := ⟨hint⟩
  have : Algebra.IsAlgebraic F B := ⟨fun x => (hint x).isAlgebraic⟩
  have : IsAlgClosure F B := ⟨inferInstance,inferInstance⟩
  have : Normal F B := IsAlgClosure.normal F B
  have : IsGalois F B := IsGalois.mk
  let basis : Set (MvPolynomial (Z n) ℤ) :=
    {q | Van H (MvPolynomial.map (Int.castRingHom B) q)}
  obtain ⟨S,hS,hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial (Z n) ℤ) basis).mp (IsNoetherian.noetherian _)
  refine ⟨S, fun x => ⟨?_, ?_⟩⟩
  · intro hx q hq
    rw [← MvPolynomial.eval_map]
    exact hS hq x hx
  intro hx
  have hvan : Ideal.span basis ≤ RingHom.ker
      (MvPolynomial.eval₂Hom (Int.castRingHom B) (pt x)) := by
    rw [show Ideal.span basis = Ideal.span (S : Set _) from hs]
    exact Ideal.span_le.mpr (fun q hq => hx q hq)
  apply hc
  intro f hf
  have hf' := descend (H := H) ⊤ F (fun g : B ≃ₐ[F] B => g.toRingEquiv)
    (fun _ _ _ => Subfield.mem_top _) (fun g => stab g.toRingEquiv.symm)
    (fun y _ hy => by
      obtain ⟨z,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) y).mpr hy
      exact z.property) f hf (fun _ => Subfield.mem_top _)
  change f ∈ RingHom.ker (eval (pt x))
  refine Ideal.span_le.mpr ?_ hf'
  rintro g ⟨hg,ha⟩
  obtain ⟨d,q,hd,hq⟩ := liftPolynomial g ha
  have hb : q ∈ basis := by
    intro y hy
    rw [hq, map_mul, hg y hy, mul_zero]
  have he : MvPolynomial.eval₂ (Int.castRingHom B) (pt x) q = 0 :=
    hvan (Ideal.subset_span hb)
  rw [← MvPolynomial.eval_map, hq, map_mul, eval_C] at he
  exact (mul_eq_zero.mp he).resolve_left hd


theorem moveParam (g : B ≃+* B) (a : Bˣ → MU B n)
    (h : ∀ i : Z n, ∃ (d : ℕ) (f : Polynomial ℤ), ∀ t : Bˣ,
      t.val ^ d * pt (a t) i = f.eval₂ (Int.castRingHom B) t.val) (t : Bˣ) :
    mov g.toRingHom (a t) = a (Units.map g.toRingHom.toMonoidHom t) := by
  let u := Units.map g.toRingHom.toMonoidHom t
  apply Units.ext
  ext i j
  let z : Z n := (true,i,j)
  change pt (mov g.toRingHom (a t)) z = pt (a u) z
  rw [pt_mov]
  obtain ⟨d,f,he⟩ := h z
  apply mul_left_cancel₀ (pow_ne_zero d u.ne_zero)
  have hh := congrArg g.toRingHom (he t)
  rw [map_mul, map_pow, Polynomial.hom_eval₂] at hh
  have hi : g.toRingHom.comp (Int.castRingHom B) = Int.castRingHom B := by
    ext z; exact map_intCast g.toRingHom z
  rw [hi] at hh
  rw [he u]
  exact hh

def spanLines (S : Set (Bˣ → MU B n)) : Submonoid (MU B n) :=
  Submonoid.closure {x : MU B n | ∃ a ∈ S, x ∈ Set.range a ∨ x⁻¹ ∈ Set.range a}

theorem lineStable (S : Set (Bˣ → MU B n))
    (h : ∀ a ∈ S, ∀ i : Z n, ∃ (d : ℕ) (f : Polynomial ℤ), ∀ t : Bˣ,
      t.val ^ d * pt (a t) i = f.eval₂ (Int.castRingHom B) t.val)
    (g : B ≃+* B) (x : MU B n) (hx : x ∈ spanLines S) :
    mov g.toRingHom x ∈ spanLines S := by
  induction hx using Submonoid.closure_induction with
  | one => rw [map_one]; exact (spanLines S).one_mem
  | mul x y _ _ ix iy => rw [map_mul]; exact (spanLines S).mul_mem ix iy
  | mem x hx =>
    obtain ⟨a,ha,ht|ht⟩ := hx
    · obtain ⟨t,rfl⟩ := ht
      exact Submonoid.subset_closure ⟨a,ha,.inl ⟨_, (moveParam g a (h a ha) t).symm⟩⟩
    · obtain ⟨t,ht⟩ := ht
      apply Submonoid.subset_closure
      refine ⟨a,ha,.inr ⟨Units.map g.toRingHom.toMonoidHom t, ?_⟩⟩
      rw [← map_inv, ← ht, moveParam g a (h a ha)]

theorem hullStable (S : Set (Bˣ → MU B n))
    (h : ∀ a ∈ S, ∀ i : Z n, ∃ (d : ℕ) (f : Polynomial ℤ), ∀ t : Bˣ,
      t.val ^ d * pt (a t) i = f.eval₂ (Int.castRingHom B) t.val)
    (hh : ∀ x, x ∈ H ↔ ∀ f : Pol B n,
      (∀ y ∈ spanLines S, eval (pt y) f = 0) → eval (pt x) f = 0)
    (g : B ≃+* B) (x : MU B n) (hx : x ∈ H) : mov g.toRingHom x ∈ H := by
  rw [hh] at hx ⊢
  intro f hf
  have h₁ (y : MU B n) :
      eval (pt (mov g.toRingHom y)) f =
      g.toRingHom (eval (pt y) (MvPolynomial.map g.symm.toRingHom f)) := by
    have h₂ := poly_mov g.toRingHom y (MvPolynomial.map g.symm.toRingHom f)
    rw [MvPolynomial.map_map, show g.toRingHom.comp g.symm.toRingHom = RingHom.id B from
      RingHom.ext fun t => g.apply_symm_apply t, MvPolynomial.map_id] at h₂
    exact h₂
  rw [h₁, hx, map_zero]
  intro y hy
  apply g.toRingHom.injective
  rw [map_zero, ← h₁]
  exact hf _ (lineStable S h g y hy)

end IntegralQuotient91


/- Use the finite packet and the model theorem from the verified integral-curves
   construction. Data setup adapted from CGandGameEngineLearner/goldbach-proofs
   lean/Conjectures/LanglandsBridges/V4IntegralCurvesRootRealization.lean
   (Apache License 2.0). Here we also descend the ideal and obtain finite
   equations over the integers using BorelModel.descend. -/
open MinWeights MinWeights.Data FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4ChevalleyCentralQuotientReduction : (by
  classical
  exact
    (by
      classical
      exact
        ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
        (∀ x:B, IsIntegral (⊥ : Subfield B) x) →
        let J:=Fin r
        let X:=J→ ℤ
        let pair:=fun a b:X=>∑ i,a i * b i
        ∀ (D:Finset (X × X)),
        (∀ d∈D,pair d.1 d.2=2) →
        (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
        (∀ d∈D,∀ e∈D,
          (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
        (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
        D.Nonempty →
        (∀ a:X,∃ c:(X × X)→ℤ, a = ∑ d∈D, c d • d.2) →
        (∀ A:Finset (X × X), A ⊆ D → A.Nonempty → A ≠ D →
          ∃ d∈A,∃ e∈D, e∉A ∧ pair d.1 e.2 ≠ 0) →
        ∃ n:ℕ,
        let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
        let Z:=fun s:ℕ=>Bool × Fin s × Fin s
        let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
        let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
          Matrix.diagonal fun i=>(ev t (w i)).val
        let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
          if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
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
        ∃ (w:Fin n→ X) (G:Subgroup (M B n)ˣ) (S:Finset (MvPolynomial (Z n) ℤ)),
        0 < n ∧ model G w D ∧ ∀ g:(M B n)ˣ,
          (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0)) →
    (by
      classical
      exact
        ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
        (∀ x:B, IsIntegral (⊥ : Subfield B) x) →
        let J:=Fin r
        let X:=J→ ℤ
        let pair:=fun a b:X=>∑ i,a i * b i
        ∀ (D:Finset (X × X)),
        (∀ d∈D,pair d.1 d.2=2) →
        (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
        (∀ d∈D,∀ e∈D,
          (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
        (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
        ∃ n:ℕ,
        let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
        let Z:=fun s:ℕ=>Bool × Fin s × Fin s
        let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
        let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
          Matrix.diagonal fun i=>(ev t (w i)).val
        let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
          if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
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
        ∃ (w:Fin n→ X) (G:Subgroup (M B n)ˣ) (S:Finset (MvPolynomial (Z n) ℤ)),
        0 < n ∧ model G w D ∧ ∀ g:(M B n)ˣ,
          (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0))) := by
  classical
  intro _ r K _ _ hint
  dsimp only
  intro D hp hi hr hd
  let d : MinWeights.Data D := ⟨hp, hi, by
    intro a ha b hb
    unfold reflWeight
    rw [pairing_comm b.2 a.1]
    exact hr a ha b hb, fun a ha b hb => (hd a ha b hb).1⟩
  obtain ⟨n, p, hn, hs, hv⟩ := finitePacket d d.base
  have hm := realization (K:=K) p hv hs
  have st : ∀ g : K ≃+* K, ∀ x ∈ group K p, BorelModel.mov g.toRingHom x ∈ group K p := by
    refine IntegralQuotient91.hullStable (lines K p) (fun a ha => ha.1.2) ?_
    intro x
    constructor
    · intro hx f hf
      exact hx f (fun y hy => hf y ((generates p y).mp hy))
    · intro hx f hf
      exact hx f (fun y hy => hf y ((generates p y).mpr hy))
  obtain ⟨S, hS⟩ := IntegralQuotient91.equations (H := group K p) hint hm.2.1 st
  exact ⟨n, p.w, group K p, S, hn, hm, hS⟩
