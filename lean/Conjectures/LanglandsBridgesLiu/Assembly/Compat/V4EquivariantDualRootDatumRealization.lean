-- Adapted from community proof Conjectures.LanglandsBridges.V4EquivariantDualRootDatumRealization.
-- Source revision d0c6131b52d870a2f0a635b560b87052ed12d9b2, original SHA256 ce74a0ab6f09245fcf0116f07c08ceb01fe9ccc34c735078b15d614309c2551a.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions
import Conjectures.LanglandsBridges.V4SplitModelScalarExtension
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4IntegralCurvesRootRealization
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4SplitBorelSeparableConjugacy


namespace IntegralChevalley91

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

end IntegralChevalley91


/- Use the finite packet and the model theorem from the verified integral-curves
   construction. Data setup adapted from CGandGameEngineLearner/goldbach-proofs
   lean/Conjectures/LanglandsBridges/V4IntegralCurvesRootRealization.lean
   (Apache License 2.0). Here we also descend the ideal and obtain finite
   equations over the integers using BorelModel.descend. -/
section
open MinWeights MinWeights.Data FL ResearchSupport.Defs.Ramanujan.PinOnlyC3

set_option maxHeartbeats 8200000 in
lemma IntegralChevalley91.integral : (by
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
      (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0)) := by
  classical
  intro r K _ _ hint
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
    refine IntegralChevalley91.hullStable (lines K p) (fun a ha => ha.1.2) ?_
    intro x
    constructor
    · intro hx f hf
      exact hx f (fun y hy => hf y ((generates p y).mp hy))
    · intro hx f hf
      exact hx f (fun y hy => hf y ((generates p y).mpr hy))
  obtain ⟨S, hS⟩ := IntegralChevalley91.equations (H := group K p) hint hm.2.1 st
  exact ⟨n, p.w, group K p, S, hn, hm, hS⟩

end

set_option maxHeartbeats 8200000 in
lemma IntegralChevalley91.split : (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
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
    ∃ (w:Fin n→ X) (G:Subgroup (M B n)ˣ),
    0 < n ∧ model G w D ∧
    (ringChar B ≠ 0 → ∃ S:Set (MvPolynomial (Z n) ℤ), ∀ g:(M B n)ˣ,
      (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0))) := by
  classical
  intro r K _ _ J X pair D h1 h2 h3 h4
  let P := (⊥ : Subfield K)
  let B := algebraicClosure P K
  have : IsAlgClosed B := (algebraicClosure.isAlgClosure P K).1
  let f : B →+* K := B.val.toRingHom
  have hi (x : B) : IsIntegral (⊥ : Subfield B) x := by
    have hm (p : P) : algebraMap P B p ∈ (⊥ : Subfield B) := by
      have he : p.val ∈ (⊥ : Subfield P).map P.subtype := by
        rw [Subfield.map_bot]; exact p.property
      obtain ⟨q,hq,he⟩ := he
      have eq : q = p := Subtype.ext he
      rw [←Subfield.map_bot (algebraMap P B)]
      exact ⟨q,hq,congrArg _ eq⟩
    let i : P →+* (⊥ : Subfield B) := (algebraMap P B).codRestrict _ hm
    exact IsIntegral.map_of_comp_eq i (RingHom.id B) rfl (Algebra.IsIntegral.isIntegral x)
  obtain ⟨n,w,G,S,hn,hm,hs⟩ := IntegralChevalley91.integral r B hi D h1 h2 h3 h4
  let T := S.image (MvPolynomial.map (Int.castRingHom B))
  have hS (g) : g ∈ G ↔ ∀ p ∈ T, MvPolynomial.eval₂ (RingHom.id B) (fun i =>
      if i.1 then g.val i.2.1 i.2.2 else g.inv i.2.1 i.2.2) p = 0 := by
    rw [hs]
    simp only [T, Finset.forall_mem_image,MvPolynomial.eval₂_map,RingHom.id_comp]
  obtain ⟨H,hH,hcut⟩ := Conjectures.LanglandsBridges.V4SplitModelScalarExtension r B D n w G T hn hm hS K f
  refine ⟨n,w,H,hn,hH,fun _ => ⟨↑S,?_⟩⟩
  intro g
  rw [hcut]
  simp only [T, Finset.forall_mem_image,MvPolynomial.eval₂_map,Finset.mem_coe,
    RingHom.ext_int (f.comp (Int.castRingHom B)) (Int.castRingHom K)]

namespace EQR
noncomputable section
open MvPolynomial
variable {n m N r : ℕ} {k : Type} [Field k] {Γ : Type} [Group Γ]
abbrev Xr (r : ℕ) := Fin r → ℤ
abbrev Lt (r : ℕ) := Xr r ≃ₗ[ℤ] Xr r
abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Z (n : ℕ) := Bool × Fin n × Fin n
abbrev P (k : Type) (n : ℕ) [CommRing k] := MvPolynomial (Z n) k
def pair (a b : Xr r) := ∑ j, a j*b j
def chi (t : Fin r → kˣ) (x : Xr r) := ∏ i, t i ^ x i
def tor (w : Fin n → Xr r) (t : Fin r → kˣ) :=
  Matrix.diagonal fun i => (chi t (w i)).val
def coord {A : Type} (x y : M A n) (j : Z n) :=
  if j.1 then x j.2.1 j.2.2 else y j.2.1 j.2.2
def pt (x : (M k n)ˣ) := coord x.val x.inv

def lin {ι : Type} (a d : ι → k) (p : MvPolynomial ι k) :=
  (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
    (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (d i)) p).coeff 1
def diff (t : M k n) := lin (coord (1 : M k n) 1) (coord t (-t))

def pin (G : Subgroup (M k n)ˣ) (w : Fin n → Xr r) (a : Xr r) (t : M k n) :=
  t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
  ∀ f, (∀ x ∈ G, MvPolynomial.eval (pt x) f = 0) → diff t f = 0

def model (G : Subgroup (M k n)ˣ) (w : Fin n → Xr r) (D : Finset (Xr r × Xr r)) :=
  let van := fun f : P k n => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
  let root := fun a : Xr r => a ≠ 0 ∧ ∃ A, pin G w a A
  (∀ f h, van (f*h) → van f ∨ van h) ∧
  (∀ g : (M k n)ˣ, (∀ f, van f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
  (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n = 0) → N = ⊥) ∧
  (∀ a : Xr r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
  (∀ t, ∃ g ∈ G, g.val = tor w t) ∧
  (∀ g ∈ G, (∀ t, Commute g.val (tor w t)) → ∃ t, g.val = tor w t) ∧
  (∀ a b : Xr r, (a,b) ∈ D ↔ root a ∧ pair a b = 2 ∧
    ∃ g ∈ G, ∀ t, g.val * tor w t * g.inv = tor w (fun i => t i / chi t a ^ b i))
def integral (G : Subgroup (M k n)ˣ) :=
  ∃ S : Set (MvPolynomial (Z n) ℤ), ∀ x : (M k n)ˣ, x ∈ G ↔
    ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom k) (pt x) f = 0

variable {G : Subgroup (M k n)ˣ} {w : Fin n → Xr r} {D : Finset (Xr r × Xr r)}
  {Δ : Finset (Xr r)} {a : Γ →* Lt r}

structure Action (G : Subgroup (M k n)ˣ) (w : Fin n → Xr r) (Δ : Finset (Xr r))
    (a : Γ →* Lt r) where
  α : Γ →* MulAut G
  ker : ∀ g, α g = 1 ↔ a g = 1
  f : Γ → Z n → P k n
  poly : ∀ g (x : G) j, eval (pt x.val) (f g j) = pt (α g x).val j
  torus : ∀ g (x : G) t, x.val.val = tor w t →
    (α g x).val.val = tor (fun i => a g⁻¹ (w i)) t
  fixed : ∀ g, ∀ x ∈ Δ, ∀ i j, ∀ t, pin G w x t → a g x = x →
    diff t (f g (true,i,j)) = t i j
  prime : ringChar k ≠ 0 → integral G →
    ∃ Q : Γ → Z n → MvPolynomial (Z n) ℤ, ∀ g (x : G) j,
      eval₂ (Int.castRingHom k) (pt x.val) (Q g j) = pt (α g x).val j

structure Layout (a : Γ →* Lt r) (n N : ℕ) where
  C : Type
  fint : Fintype C
  dec : DecidableEq C
  o : C
  tag : C → Γ
  at_o : tag o = 1
  e : Fin N ≃ Fin n × C
  move : Γ →* Equiv.Perm C
  compat : ∀ g i, a (tag (move g i)) = a g * a (tag i)
  ker : ∀ g, a g = 1 → move g = 1

local instance (b : Layout a n N) : Fintype b.C := b.fint
local instance (b : Layout a n N) : DecidableEq b.C := b.dec

namespace Layout
variable (b : Layout a n N)
def mat : (b.C → M k n) →+* M k N where
  toFun x := (Matrix.blockDiagonal x).submatrix b.e b.e
  map_one' := by
    rw [Matrix.blockDiagonal_one]
    exact Matrix.submatrix_one b.e b.e.injective
  map_zero' := by ext; simp
  map_add' := by intro x y;rw [Matrix.blockDiagonal_add];rfl
  map_mul' := by
    intro x y
    rw [Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal_mul]
    rfl

def row (j : Fin N) := (b.e j).1
def tagOf (j : Fin N) := (b.e j).2
def atC (c : b.C) (i : Fin n) := b.e.symm (i,c)
lemma at_inj (c : b.C) : Function.Injective (b.atC c) :=
  fun _ _ e => congrArg Prod.fst (b.e.symm.injective e)
lemma at_row (i : Fin N) : b.atC (b.tagOf i) (b.row i) = i :=
  b.e.symm_apply_apply _
@[simp] lemma e_at (c : b.C) (i : Fin n) : b.e (b.atC c i) = (i,c) := b.e.apply_symm_apply _
@[simp] lemma row_at (c : b.C) (i : Fin n) : b.row (b.atC c i) = i := by rw [row,e_at]
@[simp] lemma tag_at (c : b.C) (i : Fin n) : b.tagOf (b.atC c i) = c := by rw [tagOf,e_at]

lemma mat_apply (x : b.C → M k n) (i j : Fin N) :
    b.mat x i j = if b.tagOf i = b.tagOf j then x (b.tagOf i) (b.row i) (b.row j) else 0 := rfl
lemma mat_at (x : b.C → M k n) (c : b.C) (i j : Fin n) :
    b.mat x (b.atC c i) (b.atC c j) = x c i j := by simp [mat_apply]
lemma mat_inj : Function.Injective (b.mat (k:=k)) := by
  intro x y e
  ext c i j
  rw [← b.mat_at x,← b.mat_at y,e]

def perm : Γ →* Equiv.Perm (Fin N) where
  toFun g := b.e.trans ((Equiv.prodCongr (Equiv.refl _) (b.move g)).trans b.e.symm)
  map_one' := by
    apply Equiv.ext; intro i
    change b.e.symm ((b.e i).1,b.move 1 (b.e i).2) = i
    rw [map_one]
    exact b.e.symm_apply_apply _
  map_mul' := by
    intro x y
    apply Equiv.ext; intro i
    change b.e.symm ((b.e i).1,b.move (x*y) (b.e i).2) =
      b.e.symm ((b.e (b.e.symm ((b.e i).1,b.move y (b.e i).2))).1,
        b.move x (b.e (b.e.symm ((b.e i).1,b.move y (b.e i).2))).2)
    rw [b.e.apply_symm_apply,map_mul]
    rfl

@[simp] lemma perm_e (g : Γ) (i : Fin N) :
    b.e (b.perm g i) = (b.row i, b.move g (b.tagOf i)) := b.e.apply_symm_apply _
@[simp] lemma row_perm (g : Γ) (i : Fin N) : b.row (b.perm g i) = b.row i := by rw [row,perm_e]
@[simp] lemma tag_perm (g : Γ) (i : Fin N) :
    b.tagOf (b.perm g i) = b.move g (b.tagOf i) := by rw [tagOf,perm_e]

def weights (w : Fin n → Xr r) (j : Fin N) := a (b.tag (b.tagOf j)) (w (b.row j))

lemma wt_perm (w : Fin n → Xr r) (g : Γ) (i : Fin N) :
    b.weights w (b.perm g i) = a g (b.weights w i) := by
  simp only [weights,tag_perm,row_perm,b.compat];rfl
lemma wt_at (w : Fin n → Xr r) (i : Fin n) :
    b.weights w (b.atC b.o i) = w i := by
  simp [weights,b.at_o]

lemma perm_ker [NeZero n] (g : Γ) : b.perm g = 1 ↔ a g = 1 := by
  constructor
  · intro he
    have hf := b.tag_perm g (b.atC b.o 0)
    rw [he,Equiv.Perm.one_apply,tag_at] at hf
    have ht := b.compat g b.o
    rw [← hf, b.at_o, map_one,mul_one] at ht
    exact ht.symm
  intro he
  apply Equiv.ext; intro i
  apply b.e.injective
  rw [b.perm_e,b.ker g he]
  rfl
end Layout

namespace Action
variable (A : Action G w Δ a) (b : Layout a n N)

lemma same {g h : Γ} (he : a g = a h) : A.α g = A.α h := by
  have e : a (g*h⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  have h' := (A.ker _).mpr e
  rwa [map_mul,map_inv,mul_inv_eq_one] at h'

def blocks (x : G) (i : b.C) : M k n := (A.α (b.tag i)⁻¹ x).val.val

lemma bone : A.blocks b 1 = 1 := by funext c;rw [blocks,map_one];rfl
lemma bmul (x y : G) : A.blocks b (x*y) = A.blocks b x * A.blocks b y := by
  funext c
  rw [blocks,map_mul];rfl
lemma bid (x : G) : A.blocks b x b.o = x.val.val := by
  rw [blocks,b.at_o,inv_one,map_one];rfl

def diag (x : G) : (M k N)ˣ where
  val := b.mat (A.blocks b x)
  inv := b.mat (A.blocks b x⁻¹)
  val_inv := by rw [← map_mul,← A.bmul,mul_inv_cancel,A.bone,map_one]
  inv_val := by rw [← map_mul,← A.bmul,inv_mul_cancel,A.bone,map_one]

def emb : G →* (M k N)ˣ where
  toFun := A.diag b
  map_one' := by apply Units.ext;change b.mat (A.blocks b 1) = _;rw [A.bone,map_one];rfl
  map_mul' := by
    intro x y
    apply Units.ext
    change b.mat (A.blocks b (x*y)) = _
    rw [A.bmul,map_mul];rfl

lemma emb_val (x : G) : (A.emb b x).val = b.mat (A.blocks b x) := rfl
lemma emb_inv (x : G) : (A.emb b x).inv = b.mat (A.blocks b x⁻¹) := rfl
lemma emb_at (x : G) (c : b.C) (i j : Fin n) :
    (A.emb b x).val (b.atC c i) (b.atC c j) = A.blocks b x c i j := b.mat_at _ _ _ _
lemma emb_inj : Function.Injective (A.emb b) := by
  intro x y he
  apply Subtype.ext
  apply Units.ext
  rw [← A.bid b x,← A.bid b y]
  exact congrFun (b.mat_inj (congrArg Units.val he)) b.o

lemma equivariant (g : Γ) (x : G) (i j : Fin N) :
    (A.emb b (A.α g x)).val (b.perm g i) (b.perm g j) = (A.emb b x).val i j := by
  have he (c : b.C) : A.α (b.tag (b.move g c))⁻¹ * A.α g = A.α (b.tag c)⁻¹ := by
    rw [← map_mul]
    apply A.same
    rw [map_mul,map_inv,b.compat,mul_inv_rev, mul_assoc,inv_mul_cancel,mul_one,map_inv]
  simp only [emb_val,Layout.mat_apply,b.tag_perm,b.row_perm,Equiv.apply_eq_iff_eq]
  simp only [blocks,← MulAut.mul_apply,he]

def blockIndex (z : Z N) : Z n := (z.1,b.row z.2.1,b.row z.2.2)
def pos (z : Z n) : Z N := (z.1,b.atC b.o z.2.1,b.atC b.o z.2.2)
def outPoly (z : Z N) : P k n :=
  if b.tagOf z.2.1 = b.tagOf z.2.2 then
    A.f (b.tag (b.tagOf z.2.1))⁻¹ (blockIndex b z) else 0

lemma pt_pos (x : G) : pt (A.emb b x) ∘ pos b = pt x.val := by
  funext z
  simp only [Function.comp_apply,pt,pos,coord,A.emb_val,A.emb_inv,b.mat_at,A.bid]
  rfl

lemma pt_out (x : G) (z : Z N) :
    eval (pt x.val) (A.outPoly b z) = pt (A.emb b x) z := by
  by_cases e : b.tagOf z.2.1 = b.tagOf z.2.2
  · rw [outPoly,ite_eq_left e,A.poly]
    simp only [blockIndex,pt,coord,emb_val,emb_inv,Layout.mat_apply,ite_eq_left e,
      blocks,map_inv]
    rfl
  simp only [outPoly,ite_eq_right e,map_zero,pt,coord,emb_val,emb_inv,b.mat_apply,ite_self]
end Action
namespace Action
variable (A : Action G w Δ a) (b : Layout a n N)

lemma bind_out (x : G) (f : P k N) :
    eval (pt x.val) (bind₁ (A.outPoly b) f) = eval (pt (A.emb b x)) f := by
  rw [← MvPolynomial.aeval_eq_eval,MvPolynomial.aeval_bind₁,MvPolynomial.aeval_eq_eval]
  simp_rw [MvPolynomial.aeval_eq_eval]
  congr 2
  funext j
  exact A.pt_out b x j

lemma irreducible (hg : model G w D) :
    ∀ f g : P k N, (∀ y ∈ (A.emb b).range, eval (pt y) (f*g) = 0) →
    (∀ y ∈ (A.emb b).range, eval (pt y) f = 0) ∨
    (∀ y ∈ (A.emb b).range, eval (pt y) g = 0) := by
  intro f g hfg
  have hh := hg.1 (bind₁ (A.outPoly b) f) (bind₁ (A.outPoly b) g) (by
    intro x hx
    rw [← map_mul]
    exact (A.bind_out b ⟨x,hx⟩ _).trans (hfg _ ⟨_,rfl⟩))
  have step (q : P k N)
      (h : ∀ x ∈ G, eval (pt x) (bind₁ (A.outPoly b) q) = 0) :
      ∀ y ∈ (A.emb b).range, eval (pt y) q = 0 := by
    rintro _ ⟨x,rfl⟩
    rw [← A.bind_out]
    exact h _ x.property
  exact hh.imp (step _) (step _)

def stiff {R : Type} [CommRing R] (f : R →+* k) (G : Subgroup (M k n)ˣ) :=
  ∀ y : (M k n)ˣ, (∀ p : P R n, (∀ x ∈ G, eval₂Hom f (pt x) p = 0) →
    eval₂Hom f (pt y) p = 0) → y ∈ G

def pairDir (f : Z n → k) (t : Bool) : M k n := Matrix.of fun i j => f (t,i,j)

lemma pair_eq (x : (M k n)ˣ) (t : Bool) :
    pairDir (pt x) t * pairDir (pt x) (!t) = 1 := by
  cases t
  · exact x.inv_val
  exact x.val_inv

lemma pair_lift {R : Type} [CommRing R] (f : R →+* k)
    (u : Z n → k) (hu : ∀ p : P R n,
      (∀ x ∈ G, eval₂Hom f (pt x) p = 0) → eval₂Hom f u p = 0) :
    ∃ y : (M k n)ˣ, pt y = u := by
  have he (t : Bool) : pairDir u t * pairDir u (!t) = 1 := by
    ext i j
    let p : P R n := (∑ l, X (t,i,l) * X (!t,l,j)) - C ((1 : M R n) i j)
    have hv (w : Z n → k) : eval₂Hom f w p =
        (pairDir w t * pairDir w (!t)) i j - (1 : M k n) i j := by
      by_cases e : i = j <;> simp [p,map_sum,Matrix.mul_apply,pairDir,Matrix.one_apply,e]
    exact sub_eq_zero.mp ((hv u).symm.trans (hu p fun x _ => by
      rw [hv,pair_eq,sub_self]))
  refine ⟨⟨pairDir u true,pairDir u false,he true,he false⟩,?_⟩
  funext j
  rcases j with ⟨t,i,j⟩
  cases t <;> rfl

lemma lift_closed {R : Type} [CommRing R] {f : R →+* k} (h : stiff f G)
    (q : Z N → P R n) (hq : ∀ x : G, ∀ j, eval₂Hom f (pt x.val) (q j) = pt (A.emb b x) j) :
    stiff f (A.emb b).range := by
  intro y hy
  have hp (p : P R n) (hz : ∀ x ∈ G, eval₂Hom f (pt x) p = 0) :
      eval₂Hom f (pt y ∘ pos b) p = 0 := by
    rw [← eval₂Hom_rename]
    apply hy
    rintro _ ⟨x,rfl⟩
    rw [eval₂Hom_rename,A.pt_pos]
    exact hz _ x.property
  obtain ⟨x,hx⟩ := pair_lift f _ hp
  have hx' : x ∈ G := h x (fun p hz => by rw [hx];exact hp p hz)
  refine ⟨⟨x,hx'⟩,?_⟩
  apply Units.ext
  ext i j
  have he (z : Z N) : pt (A.emb b ⟨x,hx'⟩) z = pt y z := by
    rw [← hq]
    change eval₂Hom f (pt x) _ = _
    rw [hx,← eval₂Hom_rename]
    have hv := hy (rename (pos b) (q z) - X z) (by
      rintro _ ⟨x,rfl⟩
      rw [map_sub,eval₂Hom_rename,A.pt_pos,hq,eval₂Hom_X',sub_self])
    rwa [map_sub,eval₂Hom_X',sub_eq_zero] at hv
  exact he (true,i,j)

lemma closed (hg : model G w D) :
    stiff (RingHom.id k) (A.emb b).range :=
  A.lift_closed b hg.2.1 (A.outPoly b) (A.pt_out b)

lemma integral_image (hc : ringChar k ≠ 0) (h : integral G) :
    integral (A.emb b).range := by
  obtain ⟨Q,hQ⟩ := A.prime hc h
  obtain ⟨S,hS⟩ := h
  let f := Int.castRingHom k
  have hs : stiff f G := fun y hy => (hS y).mpr fun p hp =>
    hy p fun x hx => (hS x).mp hx p hp
  let q (z : Z N) : MvPolynomial (Z n) ℤ :=
    if b.tagOf z.2.1 = b.tagOf z.2.2 then
      Q (b.tag (b.tagOf z.2.1))⁻¹ (blockIndex b z) else 0
  have hq (x : G) (z : Z N) : eval₂Hom f (pt x.val) (q z) = pt (A.emb b x) z := by
    by_cases e : b.tagOf z.2.1 = b.tagOf z.2.2
    · rw [show q z = _ from ite_eq_left e]
      change eval₂ (Int.castRingHom k) (pt x.val) _ = _
      rw [hQ]
      simp only [blockIndex,pt,coord,emb_val,emb_inv,Layout.mat_apply,ite_eq_left e,
        blocks,map_inv]
      rfl
    simp only [q,ite_eq_right e,map_zero,pt,coord,emb_val,emb_inv,b.mat_apply,ite_self]
  exact ⟨{p | ∀ x ∈ (A.emb b).range, eval₂Hom f (pt x) p = 0},
    fun y => ⟨fun hy _ hp => hp y hy, A.lift_closed b hs q hq y⟩⟩

lemma nil_pow {x : M k n} (hn : IsNilpotent x) : x^n = 0 := by
  have hn' : IsNilpotent (Matrix.toLin' x) := hn.map Matrix.toLinAlgEquiv'
  have he := hn'.charpoly_eq_X_pow_finrank
  rw [Matrix.charpoly_toLin',Module.finrank_pi,Fintype.card_fin] at he
  have he' := Matrix.aeval_self_charpoly x
  rwa [he,map_pow,Polynomial.aeval_X] at he'

lemma noNorm (hg : model G w D) (U : Subgroup (A.emb b).range) (hu : U.Normal)
    (hU : ∀ x ∈ U, (x.val.val - 1)^N = 0) : U = ⊥ := by
  let ι := (A.emb b).rangeRestrict
  have hz : U.comap ι = ⊥ := by
    apply hg.2.2.1 _ (Subgroup.normal_comap _)
    intro x hx
    have e : ((A.emb b x).val - 1)^N = 0 := hU (ι x) hx
    rw [A.emb_val,← map_one (b.mat (k:=k)),←map_sub,←map_pow,←map_zero (b.mat (k:=k))] at e
    have he := congrFun (b.mat_inj e) b.o
    rw [Pi.pow_apply,Pi.sub_apply,A.bid,Pi.one_apply,Pi.zero_apply] at he
    exact nil_pow ⟨N,he⟩
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := (A.emb b).rangeRestrict_surjective y
  have hx : x ∈ U.comap ι := hy
  rw [hz,Subgroup.mem_bot] at hx
  rw [hx,map_one]
  exact Subgroup.one_mem _

lemma gen (b : Layout a n N) (hg : model G w D) (v : Xr r) :
    ∃ e : Fin N → ℤ, ∀ j, v j = ∑ i, e i * b.weights w i j := by
  obtain ⟨e,he⟩ := hg.2.2.2.1 v
  refine ⟨fun i => if b.tagOf i = b.o then e (b.row i) else 0,?_⟩
  intro j
  rw [he]
  apply Fintype.sum_of_injective _ (b.at_inj b.o)
  · intro i hi;dsimp only
    rw [ite_eq_right (show b.tagOf i ≠ b.o from fun e => hi ⟨b.row i,e ▸ b.at_row i⟩),zero_mul]
  intro i
  simp only [b.tag_at,b.row_at,b.wt_at,ite_true]

lemma tor_emb {x : G} {t : Fin r → kˣ} (hx : x.val.val = tor w t) :
    (A.emb b x).val = tor (b.weights w) t := by
  have he (c : b.C) : A.blocks b x c = tor (fun i => a (b.tag c) (w i)) t := by
    rw [blocks,A.torus _ _ t hx, inv_inv]
  rw [A.emb_val,funext he]
  change (Matrix.blockDiagonal (fun c => Matrix.diagonal
    (fun i => (chi t (a (b.tag c) (w i))).val))).submatrix b.e b.e = _
  rw [Matrix.blockDiagonal_diagonal (fun c i => (chi t (a (b.tag c) (w i))).val),
      Matrix.submatrix_diagonal _ b.e b.e.injective]
  rfl

lemma tor_exists (hg : model G w D) (t : Fin r → kˣ) :
    ∃ y ∈ (A.emb b).range, y.val = tor (b.weights w) t := by
  obtain ⟨x,hx,he⟩ := hg.2.2.2.2.1 t
  exact ⟨_,⟨⟨x,hx⟩,rfl⟩,A.tor_emb b he⟩

lemma refl_eq (x y : G) :
    (A.emb b x).val = (A.emb b y).val ↔ x.val.val = y.val.val := by
  exact ⟨fun he => congrArg (fun x : G => x.val.val) (A.emb_inj b (Units.ext he)),
    fun he => congrArg (fun x : G => (A.emb b x).val) (Subtype.ext (Units.ext he))⟩

lemma central (hg : model G w D) :
    ∀ y ∈ (A.emb b).range, (∀ t, Commute y.val (tor (b.weights w) t)) →
    ∃ t, y.val = tor (b.weights w) t := by
  rintro _ ⟨x,rfl⟩ hc
  obtain ⟨t,ht⟩ := hg.2.2.2.2.2.1 x.val x.property (by
    intro t
    obtain ⟨z,hz,he⟩ := hg.2.2.2.2.1 t
    let z' : G := ⟨z,hz⟩
    rw [← he]
    have he' := (hc t).eq
    rw [← A.tor_emb b (x:=z') he,← Units.val_mul,← Units.val_mul,← map_mul,← map_mul] at he'
    exact (A.refl_eq b _ _).mp he')
  exact ⟨t,A.tor_emb b ht⟩

lemma tor_act (hg : model G w D) (x : G) (t s : Fin r → kˣ) :
    (A.emb b x).val * tor (b.weights w) t * (A.emb b x).inv = tor (b.weights w) s ↔
      x.val.val * tor w t * x.val.inv = tor w s := by
  obtain ⟨y,hy,hyt⟩ := hg.2.2.2.2.1 t
  obtain ⟨z,hz,hzs⟩ := hg.2.2.2.2.1 s
  let u : G := ⟨y,hy⟩
  let v : G := ⟨z,hz⟩
  have e := A.refl_eq b (x*u*x⁻¹) v
  rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul] at e
  rw [← A.tor_emb b (x:=u) hyt,← A.tor_emb b (x:=v) hzs,← hyt,← hzs]
  exact e

end Action
section Jet
variable {ι η : Type} (u v : ι → k)
def curve := eval₂Hom (Polynomial.C : k →+* Polynomial k)
    (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i))

lemma curve_at (p : MvPolynomial ι k) : (curve u v p).coeff 0 = eval u p := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have he : (Polynomial.evalRingHom 0).comp (curve u v) = eval u := by
    ext i <;> simp [curve]
  exact DFunLike.congr_fun he p

lemma lin_add (p q : MvPolynomial ι k) : lin u v (p+q) = lin u v p + lin u v q := by
  change (curve u v _).coeff _ = _
  rw [map_add,Polynomial.coeff_add];rfl
lemma lin_sub (p q : MvPolynomial ι k) : lin u v (p-q) = lin u v p - lin u v q := by
  change (curve u v _).coeff _ = _
  rw [map_sub,Polynomial.coeff_sub];rfl

lemma lin_sum {α : Type} (s : Finset α) (p : α → MvPolynomial ι k) :
    lin u v (∑ i ∈ s, p i) = ∑ i ∈ s, lin u v (p i) := by
  change (curve u v _).coeff _ = _
  rw [map_sum,Polynomial.finsetSum_coeff];rfl

lemma lin_C (c : k) : lin u v (C c) = 0 := by
  simp [lin]
lemma lin_X (i : ι) : lin u v (X i) = v i := by
  simp [lin,Polynomial.coeff_C]
lemma lin_zero : lin u v 0 = 0 := by simpa using lin_C u v 0

lemma lin_mul (p q : MvPolynomial ι k) :
    lin u v (p*q) = eval u p * lin u v q + lin u v p * eval u q := by
  change (curve u v _).coeff 1 = _
  rw [map_mul,Polynomial.coeff_mul]
  have he : Finset.HasAntidiagonal.antidiagonal (1:ℕ) = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) := by decide
  rw [he,Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [curve_at]
  rfl

lemma lin_scale (c : k) (p : MvPolynomial ι k) :
    lin u (c • v) p = c * lin u v p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [lin_C,lin_C,mul_zero]
  | add p q hp hq => rw [lin_add,lin_add,hp,hq,mul_add]
  | mul_X p i hp =>
    rw [lin_mul,lin_mul,hp,lin_X,lin_X,Pi.smul_apply,smul_eq_mul];ring

lemma lin_bind (f : η → MvPolynomial ι k) (p : MvPolynomial η k) :
    lin u v (bind₁ f p) = lin (eval u ∘ f) (lin u v ∘ f) p := by
  have h (q : MvPolynomial η k) : eval u (bind₁ f q) = eval (eval u ∘ f) q := by
    rw [← aeval_eq_eval,aeval_bind₁,aeval_eq_eval,aeval_eq_eval]
    rfl
  induction p using MvPolynomial.induction_on with
  | C a => rw [bind₁_C_right,lin_C,lin_C]
  | add p q hp hq => rw [map_add,lin_add,lin_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,lin_mul,lin_mul,h,h,hp,bind₁_X_right,lin_X]
    rfl
end Jet

def base (k : Type) [Field k] (n : ℕ) := pt (1 : (M k n)ˣ)
def vel (t : M k n) := coord t (-t)
def tangent (G : Subgroup (M k n)ˣ) (v : Z n → k) :=
  ∀ f : P k n, (∀ x ∈ G, eval (pt x) f = 0) → lin (base k n) v f = 0
lemma agree {v : Z n → k} (ht : tangent G v) {f g : P k n}
    (he : ∀ x : G, eval (pt x.val) f = eval (pt x.val) g) :
    lin (base k n) v f = lin (base k n) v g := by
  rw [← sub_eq_zero,← lin_sub]
  exact ht _ fun x hx => by rw [map_sub,he ⟨x,hx⟩,sub_self]

lemma tanLift {v : Z n → k} (ht : tangent G v) :
    v = vel (Action.pairDir v true) := by
  have hi (i j : Fin n) : v (false,i,j) = -v (true,i,j) := by
    let p : P k n := ∑ l, X (true,i,l) * X (false,l,j)
    have hp := agree ht (f:=p) (g:=C ((1:M k n) i j)) (by
      intro x
      rw [eval_C]
      simp only [p,map_sum,map_mul,eval_X]
      exact congrArg (fun a : M k n => a i j) x.val.val_inv)
    simp only [p,lin_sum,lin_mul,eval_X,lin_X,lin_C] at hp
    have h1 (a b : Fin n) (d : Bool) : base k n (d,a,b) = (1:M k n) a b := by
      cases d <;> rfl
    simp only [h1,Finset.sum_add_distrib,Matrix.one_apply,ite_mul,mul_ite,one_mul,mul_one,
      zero_mul,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hp
    exact eq_neg_of_add_eq_zero_left hp
  funext ⟨d,i,j⟩
  cases d
  · exact hi i j
  rfl

lemma chain {H : Subgroup (M k N)ˣ} (u : G →* H) (f : Z N → P k n)
    (h : ∀ x : G, ∀ j, eval (pt x.val) (f j) = pt (u x).val j)
    {v : Z n → k} (ht : tangent G v) :
    tangent H (lin (base k n) v ∘ f) := by
  intro p hp
  have h1 : eval (base k n) ∘ f = base k N := by
    funext j
    exact (h 1 j).trans (by rw [map_one];rfl)
  rw [← h1,← lin_bind]
  apply ht
  intro x hx
  have he : eval (pt x) ∘ f = pt (u ⟨x,hx⟩).val := funext (h ⟨x,hx⟩)
  rw [← aeval_eq_eval,aeval_bind₁,aeval_eq_eval,aeval_eq_eval]
  exact (congrArg (fun t => eval t p) he).trans (hp _ (u ⟨x,hx⟩).property)

lemma tanExt {v : Z n → k} (ht : tangent G v) (u : G →* (M k N)ˣ)
    {f q : Z N → P k n}
    (hf : ∀ x : G, ∀ j, eval (pt x.val) (f j) = pt (u x) j)
    (hq : ∀ x : G, ∀ j, eval (pt x.val) (q j) = pt (u x) j) :
    lin (base k n) v ∘ f = lin (base k n) v ∘ q :=
  funext fun j => agree ht fun x => (hf x j).trans (hq x j).symm

lemma vel_inj {t u : M k n} (h : vel t = vel u) : t = u :=
  Matrix.ext fun i j => congrFun h (true,i,j)

namespace Action
variable (A : Action G w Δ a) (b : Layout a n N)
def project (b : Layout a n N) (t : M k N) :=
  t.submatrix (b.atC b.o) (b.atC b.o)
lemma proj_vel (t : M k N) : vel (project b t) = vel t ∘ pos b := by
  funext ⟨c,i,j⟩
  cases c <;> rfl
include A in
lemma proj_id : base k n = base k N ∘ pos b := by
  have h := A.pt_pos b 1
  rw [map_one] at h
  exact h.symm

lemma pull {t : M k N} (ht : tangent (A.emb b).range (vel t)) :
    tangent G (vel (project b t)) := by
  intro p hp
  have hq : ∀ x ∈ (A.emb b).range, eval (pt x) (rename (pos b) p) = 0 := by
    rintro _ ⟨x,rfl⟩
    rw [eval_rename,A.pt_pos]
    exact hp _ x.property
  have he := ht _ hq
  unfold lin at *
  rw [eval₂_rename] at he
  rw [proj_vel,A.proj_id b]
  exact he

lemma descend {t : M k N} (ht : tangent (A.emb b).range (vel t)) (j : Z N) :
    diff (project b t) (A.outPoly b j) = vel t j := by
  have hh : lin (base k N) (vel t) (rename (pos b) (A.outPoly b j)) = vel t j := by
    rw [← lin_X (base k N) (vel t) j]
    apply agree ht
    rintro ⟨_,x,rfl⟩
    change eval (pt (A.emb b x)) _ = eval (pt (A.emb b x)) _
    rw [eval_rename,A.pt_pos,eval_X,A.pt_out]
  change lin (base k n) (vel (project b t)) _ = _
  rw [A.proj_id b,proj_vel]
  unfold lin at *
  rw [eval₂_rename] at hh
  exact hh

lemma proj_nonzero {t : M k N} (hn : t ≠ 0) (ht : tangent (A.emb b).range (vel t)) :
    project b t ≠ 0 := by
  intro e
  apply hn
  ext i j
  have hh := A.descend b ht (true,i,j)
  have hz : vel (project b t) = (0:k) • (vel (project b t)) := by
    rw [zero_smul,e];funext ⟨c,i,j⟩;cases c <;> simp [vel,coord]
  change lin (base k n) (vel (project b t)) _ = t i j at hh
  rw [hz,lin_scale,zero_mul] at hh
  exact hh.symm

lemma projectPin {x : Xr r} {t : M k N}
    (ht : pin (A.emb b).range (b.weights w) x t) :
    pin G w x (project b t) := by
  refine ⟨A.proj_nonzero b ht.1 ht.2.2,?_,A.pull b ht.2.2⟩
  intro i j hne
  have he := ht.2.1 (b.atC b.o i) (b.atC b.o j) hne
  rwa [b.wt_at,b.wt_at] at he

def induce (v : M k n) : M k N :=
  pairDir (lin (base k n) (vel v) ∘ A.outPoly b) true

lemma induce_vel {v : M k n} (hv : tangent G (vel v)) :
    vel (A.induce b v) = lin (base k n) (vel v) ∘ A.outPoly b :=
  (tanLift (chain (A.emb b).rangeRestrict (A.outPoly b) (A.pt_out b) hv)).symm

lemma induce_tan {v : M k n} (hv : tangent G (vel v)) :
    tangent (A.emb b).range (vel (A.induce b v)) := by
  rw [A.induce_vel b hv]
  exact chain (A.emb b).rangeRestrict (A.outPoly b) (A.pt_out b) hv

lemma induce_proj {v : M k n} (hv : tangent G (vel v)) :
    project b (A.induce b v) = v := by
  apply vel_inj
  rw [proj_vel,A.induce_vel b hv]
  funext j
  change lin _ _ (A.outPoly b (pos b j)) = _
  rw [← lin_X (base k n) (vel v) j]
  apply agree hv
  intro x
  rw [A.pt_out,eval_X]
  exact congrFun (A.pt_pos b x) j

lemma chi_sub (t : Fin r → kˣ) (x y : Xr r) : chi t (x-y) = chi t x / chi t y := by
  simp only [chi,Pi.sub_apply,zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]

lemma chi_ext [Infinite k] {x y : Xr r} (h : ∀ t : Fin r → kˣ, (chi t x).val = (chi t y).val) :
    x = y := by
  classical
  funext j
  by_contra hn
  have hd : 0 < (x j - y j).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)
  have hc (c : kˣ) : c^(x j - y j) = 1 := by
    let t := fun i => if i = j then c else 1
    have he : chi t (x-y) = 1 := by rw [chi_sub,Units.ext (h t),div_self']
    rw [chi,Finset.prod_eq_single j] at he
    · simpa [t] using he
    · intro i _ e; simp [t,e]
    · simp
  apply (Set.infinite_univ (α:=k))
  refine ((Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero hd (1:k))).insert 0).subset ?_
  intro z _
  by_cases hz : z = 0
  · exact .inl hz
  right
  let c := Units.mk0 z hz
  have hh : c^(x j - y j).natAbs = 1 := by
    rw [←zpow_natCast,Int.natCast_natAbs]
    rcases abs_choice (x j-y j) with e|e
    · rw [e,hc]
    rw [e,zpow_neg,hc,inv_one]
  have he : z^(x j-y j).natAbs = 1 := by
    simpa [c] using congrArg Units.val hh
  simp [Polynomial.IsRoot,he]

def alphaZ (w : Fin n → Xr r) (j : Z n) := w j.2.1 - w j.2.2
def twist (w : Fin n → Xr r) (t : Fin r → kˣ) (j : Z n) : P k n :=
  C (chi t (alphaZ w j)).val * X j

lemma torInv {y : G} {t : Fin r → kˣ} (hy : y.val.val = tor w t) :
    y.val.inv = Matrix.diagonal fun i => ((chi t (w i))⁻¹).val := by
  let z := Matrix.diagonal fun i => ((chi t (w i))⁻¹).val
  have hz : y.val.val * z = 1 := by
    rw [hy,tor,Matrix.diagonal_mul_diagonal]
    simp only [← Units.val_mul, mul_inv_cancel,Units.val_one,Matrix.diagonal_one]
  exact (left_inv_eq_right_inv y.val.inv_val hz)

lemma tor_conj {y : G} {t : Fin r → kˣ} (hy : y.val.val = tor w t) (x : G) (j : Z n) :
    pt (y*x*y⁻¹).val j = (chi t (alphaZ w j)).val * pt x.val j := by
  have he (u : G) (i l : Fin n) :
      (y*u*y⁻¹).val.val i l = (chi t (w i-w l)).val * u.val.val i l := by
    change (y.val.val * u.val.val * y.val.inv) i l = _
    rw [torInv hy,hy,tor,Matrix.mul_diagonal,Matrix.diagonal_mul,chi_sub,div_eq_mul_inv,Units.val_mul]
    ring
  rcases j with ⟨c,i,l⟩
  cases c
  · change (↑((y*x*y⁻¹)⁻¹ : G) : (M k n)ˣ).val i l = _
    rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
    exact he x⁻¹ _ _
  exact he x _ _

lemma twist_base {y : G} {t : Fin r → kˣ} (hy : y.val.val = tor w t) :
    eval (base k n) ∘ twist w t = base k n := by
  funext j
  change eval (pt (1:G).val) (twist w t j) = pt (1:G).val j
  rw [twist,map_mul,eval_C,eval_X,← tor_conj hy,mul_one,mul_inv_cancel]

lemma twist_vel {x : Xr r} {v : M k n} (hv : pin G w x v) (t : Fin r → kˣ) :
    lin (base k n) (vel v) ∘ twist w t = (chi t x).val • vel v := by
  funext j
  simp only [Function.comp_apply,twist,lin_mul,lin_C,lin_X,eval_C,zero_mul,add_zero,
    Pi.smul_apply,smul_eq_mul]
  by_cases e : v j.2.1 j.2.2 = 0
  · simp [vel,coord,e]
  rw [alphaZ,hv.2.1 _ _ e]

lemma inducePin [Infinite k] (hg : model G w D) {x : Xr r} {v : M k n} (hv : pin G w x v) :
    pin (A.emb b).range (b.weights w) x (A.induce b v) := by
  have ht : tangent G (vel v) := hv.2.2
  refine ⟨?_,?_,A.induce_tan b ht⟩
  · intro he
    apply hv.1
    rw [← A.induce_proj b ht,he]; rfl
  intro i j hn
  let z := (true,i,j)
  let f := A.outPoly b z
  have hd : lin (base k n) (vel v) f ≠ 0 := hn
  apply chi_ext (k:=k)
  intro t
  obtain ⟨y,hy,he⟩ := hg.2.2.2.2.1 t
  let c := (chi t (b.weights w i - b.weights w j)).val
  have hh : lin (base k n) (vel v) (bind₁ (twist w t) f) =
      lin (base k n) (vel v) (C c * f) := by
    apply agree ht
    intro u
    have he' : eval (pt u.val) ∘ twist w t = pt ((⟨y,hy⟩ : G)*u*⟨y,hy⟩⁻¹).val := by
      funext l
      rw [Function.comp_apply,twist,map_mul,eval_C,eval_X,tor_conj he]
    have e1 : eval (pt u.val) (bind₁ (twist w t) f) =
        eval (eval (pt u.val) ∘ twist w t) f := by
      rw [← aeval_eq_eval,aeval_bind₁,aeval_eq_eval,aeval_eq_eval];rfl
    rw [e1,he',map_mul,eval_C]
    unfold f
    rw [A.pt_out,A.pt_out]
    exact (show (A.emb b (⟨y,hy⟩*u*⟨y,hy⟩⁻¹)).val i j = _ by
      rw [map_mul,map_mul,map_inv]
      change ((A.emb b ⟨y,hy⟩).val * (A.emb b u).val * (A.emb b ⟨y,hy⟩).inv) i j =
        c * (A.emb b u).val i j
      have hyt : (A.emb b ⟨y,hy⟩).val = tor (b.weights w) t := A.tor_emb b he
      let D' := (A.emb b).range
      have hyt' : (A.emb b ⟨y,hy⟩).inv = Matrix.diagonal
          (fun l => ((chi t (b.weights w l))⁻¹).val) :=
        torInv (G:=D') (y:=(A.emb b).rangeRestrict ⟨y,hy⟩) hyt
      rw [hyt',hyt,tor,Matrix.mul_diagonal,Matrix.diagonal_mul]
      unfold c
      rw [chi_sub,div_eq_mul_inv,Units.val_mul];ring)
  rw [lin_bind, twist_base (y:=(⟨y,hy⟩:G)) he,twist_vel hv,lin_scale,
    lin_mul,lin_C,eval_C,zero_mul,add_zero] at hh
  exact mul_right_cancel₀ hd hh.symm

lemma roots [Infinite k] (hg : model G w D) (x : Xr r) :
    (∃ t, pin (A.emb b).range (b.weights w) x t) ↔ (∃ t, pin G w x t) :=
  ⟨fun ⟨_,he⟩ => ⟨_,A.projectPin b he⟩,fun ⟨_,he⟩ => ⟨_,A.inducePin b hg he⟩⟩

lemma model_emb [Infinite k] (hg : model G w D) :
    model (A.emb b).range (b.weights w) D := by
  refine ⟨A.irreducible b hg,A.closed b hg,A.noNorm b hg,gen b hg,A.tor_exists b hg,
    A.central b hg,?_⟩
  intro x y
  rw [hg.2.2.2.2.2.2 x y]
  simp only [A.roots b hg]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨_,⟨⟨u,hu⟩,rfl⟩, fun t => (A.tor_act b hg _ _ _).mpr (he t)⟩
  rintro ⟨_,⟨u,rfl⟩,he⟩
  exact ⟨_,u.property,fun t => (A.tor_act b hg _ _ _).mp (he t)⟩

lemma stable {x : Xr r} (hx : x ∈ Δ) {t : M k n} (ht : pin G w x t)
    {g : Γ} (hg : a g x = x) :
    lin (base k n) (vel t) ∘ A.f g = vel t := by
  have h1 := chain (A.α g).toMonoidHom (A.f g) (A.poly g)
    (show tangent G (vel t) from ht.2.2)
  rw [tanLift h1]
  congr 1
  ext i j
  exact A.fixed g x hx i j t ht hg

lemma pinFixed {x : Xr r} (hx : x ∈ Δ) {t : M k N}
    (ht : pin (A.emb b).range (b.weights w) x t)
    {g : Γ} (hg : a g x = x) (i j : Fin N) :
    t (b.perm g i) (b.perm g j) = t i j := by
  let v := project b t
  let z := (true,i,j)
  let z' := (true,b.perm g i,b.perm g j)
  have hh := A.projectPin b ht
  have he : lin (base k n) (vel v) (bind₁ (A.f g) (A.outPoly b z')) =
      lin (base k n) (vel v) (A.outPoly b z) := by
    apply agree (show tangent G (vel v) from hh.2.2)
    intro u
    have he : eval (pt u.val) ∘ A.f g = pt (A.α g u).val := funext (A.poly g u)
    rw [← aeval_eq_eval,aeval_bind₁]
    simp only [aeval_eq_eval]
    have ex : (fun i => eval (pt u.val) (A.f g i)) = pt (A.α g u).val := he
    rw [ex,A.pt_out,A.pt_out]
    exact A.equivariant b g u i j
  have h1 : eval (base k n) ∘ A.f g = base k n := by
    funext l
    exact (A.poly g 1 l).trans (by rw [map_one];rfl)
  rw [lin_bind,h1,A.stable hx hh hg] at he
  have h2 (l : Z N) : lin (base k n) (vel v) (A.outPoly b l) = vel t l :=
    A.descend b ht.2.2 l
  rw [h2,h2] at he
  exact he

end Action


lemma makeLayout {U : Type} [Group U] [Fintype U] [NeZero m]
    (q : Γ →* U) (hs : Function.Surjective q) (hk : ∀ g, a g=1 ↔ q g=1)
    (hN : N=n*(m*Fintype.card U)) : Nonempty (Layout a n N) := by
  classical
  let s : U → Γ := fun u => if u=1 then 1 else Function.surjInv hs u
  have hs' (u : U) : q (s u) = u := by
    by_cases h : u = 1
    · simp [s,h]
    · simp [s,h,Function.surjInv_eq hs]
  have ha {g h : Γ} (e : q g=q h) : a g=a h := by
    have H := (hk (g*h⁻¹)).mpr (by rw [map_mul,map_inv,e,mul_inv_cancel])
    rwa [map_mul,map_inv,mul_inv_eq_one] at H
  let move : Γ →* Equiv.Perm (Fin m × U) :=
    { toFun := fun g => Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft (q g))
      map_one' := by
        apply Equiv.ext; intro i
        change (i.1,q 1*i.2)=i
        rw [map_one,one_mul]
      map_mul' := by
        intro g h
        apply Equiv.ext;intro i
        change (i.1,q (g*h)*i.2) = (i.1,q g*(q h*i.2))
        rw [map_mul,mul_assoc] }
  refine ⟨⟨Fin m × U,inferInstance,inferInstance,(0,1),fun i => s i.2,
    by simp [s],Fintype.equivOfCardEq (by simp [hN,Fintype.card_prod]),move,?_,?_⟩⟩
  · intro g i
    change a (s (q g*i.2)) = a g*a (s i.2)
    rw [← map_mul]
    apply ha
    rw [hs',map_mul,hs']
  · intro g hg
    apply Equiv.ext;intro i
    change (i.1,q g*i.2) = i
    rw [(hk g).mp hg,one_mul]


lemma pair_comm (x y : Xr r) : pair x y = pair y x := by simp [pair,mul_comm]

lemma expand_w (hg : model G w D) (x : Xr r) : ∃ e : Fin n → ℤ, x = ∑ i, e i • w i := by
  obtain ⟨e,he⟩ := hg.2.2.2.1 x
  exact ⟨e,funext fun j => by simpa [Finset.sum_apply] using he j⟩

lemma fixed_weights (hg : model G w D) {u : Lt r} (h : ∀ i, u (w i) = w i) : u = 1 := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨e,rfl⟩ := expand_w hg x
  rw [map_sum]; simp only [map_zsmul,h];rfl

lemma separates (hg : model G w D) {x y : Xr r}
    (h : ∀ i, pair (w i) x = pair (w i) y) : x=y := by
  have H (z : Xr r) : pair z x = pair z y := by
    obtain ⟨e,hz⟩ := hg.2.2.2.1 z
    have he (v : Xr r) : pair z v = ∑ i, e i * pair (w i) v := by
      simp only [pair,hz,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    rw [he,he];simp_rw [h]
  funext j
  simpa [pair,Pi.single_apply] using H (Pi.single j 1)

lemma fixed_lattice (hg : model G w D) (g : Γ) (v : Γ →* Lt r)
    (hp : ∀ g x y, pair (a g x) (v g y) = pair x y)
    (σ : Γ →* Equiv.Perm (Fin n)) (hw : ∀ i, w (σ g i) = a g (w i))
    {x : Xr r} (h : ∀ i, pair (w (σ g i)) x = pair (w i) x) : v g x=x := by
  apply separates hg
  intro i
  obtain ⟨j,rfl⟩ := (σ g).surjective i
  rw [h,hw,hp]

omit [Field k] in
lemma invmat {σ : Γ →* Equiv.Perm (Fin n)} {g : Γ} {x y : M k n}
    (h : ∀ i j, y (σ g i) (σ g j) = x i j) :
    y = Matrix.of fun i j => x (σ g⁻¹ i) (σ g⁻¹ j) := by
  ext i j
  simp [← h,map_inv]


lemma dual_valid
    (h1 : ∀ d∈D,pair d.1 d.2=2)
    (h2 : ∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e)
    (h3 : ∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D)
    (h4 : ∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) :
    let D' := D.image Prod.swap
    (∀ d∈D',pair d.1 d.2=2) ∧
    (∀ d∈D',∀ e∈D',(d.1=e.1 ∨ d.2=e.2) → d=e) ∧
    (∀ d∈D',∀ e∈D',
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D') ∧
    (∀ d∈D',∀ e∈D',e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    exact (pair_comm _ _).trans (h1 x hx)
  · intro d hd e he h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    exact congrArg Prod.swap (h2 x hx y hy h.symm)
  · intro d hd e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image.mpr ⟨_,h3 x hx y hy,?_⟩
    simp only [Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk]
    rw [pair_comm y.2 x.1,pair_comm x.2 y.1]
  · intro d hd e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    exact (h4 x hx y hy).symm

lemma posStable (h : Xr r) (v : Γ →* Lt r)
    (hp : ∀ g x y, pair (a g x) (v g y) = pair x y)
    (hd : ∀ g:Γ,∀ d∈D,(a g d.1,v g d.2)∈D)
    (hh : ∀ g:Γ,v g h=h) (g : Γ) (x y : Xr r) :
    let pos := D.filter fun d=>0 < pair d.1 h
    ((a g x,v g y)∈D ↔ (x,y)∈D) ∧ ((a g x,v g y)∈pos ↔ (x,y)∈pos) := by
  have H : (a g x,v g y)∈D ↔ (x,y)∈D := by
    refine ⟨fun e => ?_,hd g (x,y)⟩
    simpa [map_inv] using hd g⁻¹ _ e
  have K := hp g x h
  rw [hh] at K
  exact ⟨H,by simp only [Finset.mem_filter,H,K]⟩

end
end EQR
open EQR
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4EquivariantDualRootDatumRealization : (by
  classical
  exact
    ∀ (r p:ℕ) [Fact p.Prime] (B k:Type) [Field B] [IsAlgClosed B] [CharP B p]
      [Field k] [IsAlgClosed k] [CharZero k] (Γ:Type) [Group Γ] [TopologicalSpace Γ],
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)) (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    (∀ d∈D,pair d.1 h≠0) →
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) →
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) →
    (∀ g:Γ,β g h=h) →
    Set.Finite (Set.range α) → IsOpen (α.ker:Set Γ) →
    ∃ n:ℕ,
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    ∃ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (σ τ:Γ →* Equiv.Perm I),
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n ∧ (∀ g,g∈G↔eqs g) ∧
    model B G w D ∧ model k L u (D.image Prod.swap) ∧
    (∀ g i,w (σ g i)=α g (w i) ∧ u (τ g i)=β g (u i)) ∧
    (∀ g:Γ,C g ↔ α g=1) ∧
    IsOpen (σ.ker:Set Γ) ∧ fix h ∧
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) ∧
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) ∧
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j)) := by
  classical
  intro r p hp B k _ _ _ _ _ _ Γ _ _ J X pairing D h α β h1 h2 h3 h4 hreg hpair hd hh hf hop
  have hf' : Finite ↥(α.range) := hf.to_subtype
  obtain ⟨_,hk,_,_,sB,sk⟩ := Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions Γ r D h α β hf' hreg hpair (posStable h β hpair hd hh)
  obtain ⟨n,w,G,hn,hG,iG⟩ := IntegralChevalley91.split r B D h1 h2 h3 h4
  obtain ⟨d1,d2,d3,d4⟩ := dual_valid h1 h2 h3 h4
  obtain ⟨m,v,L,hm,hL,_⟩ := IntegralChevalley91.split r k (D.image Prod.swap) d1 d2 d3 d4
  let pos : Finset (X × X) := D.filter fun d => 0 < pairing d.1 h
  let Δ : Finset (X × X) := pos.filter fun d => ∀ x∈pos,∀ y∈pos,d.1 ≠ x.1 + y.1
  have baseH (d : X × X) (e : d∈pos ∧ ∀ x∈pos,∀ y∈pos,d.1 ≠ x.1 + y.1) : d ∈ Δ := by
    unfold Δ
    rw [Finset.mem_filter]
    exact e
  obtain ⟨⟨u,hu,iu⟩,sB⟩ := sB B n G w hn hG
  obtain ⟨φ,⟨toφ,F,hF,_⟩,_,_,kφ,dφ,iφ⟩ := sB u hu
  let A : Action G w (Δ.image Prod.fst) α :=
    ⟨φ,kφ,F,hF,toφ,fun g x hx i j => (dφ F hF g x (by simpa only [Finset.mem_image,Finset.mem_filter,Δ,pos,pairing] using hx) i j).2,
      fun hc he => iφ hc he (iu hc he)⟩
  obtain ⟨⟨z,hz,iz⟩,sk⟩ := sk k m L v hm hL
  obtain ⟨ψ,⟨toψ,P',hP,_⟩,_,_,kψ,dψ,iψ⟩ := sk z hz
  let A' : Action L v (Δ.image Prod.snd) β :=
    ⟨ψ,kψ,P',hP,toψ,fun g x hx i j => (dψ P' hP g x (by simpa only [Finset.mem_image,Finset.mem_filter,Δ,pos,pairing] using hx) i j).2,
      fun hc he => iψ hc he (iz hc he)⟩
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  let : Fintype ↥α.range := Fintype.ofFinite _
  let N := n*(m*Fintype.card ↥α.range)
  have he (g : Γ) : α g=1 ↔ α.rangeRestrict g=1 :=
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  obtain ⟨b⟩ := makeLayout (a:=α) (n:=n) (m:=m) (N:=N) α.rangeRestrict
    α.rangeRestrict_surjective he rfl
  obtain ⟨c⟩ := makeLayout (a:=β) (n:=m) (m:=n) (N:=N) α.rangeRestrict
    α.rangeRestrict_surjective (fun g => (hk g).symm.trans (he g)) (by unfold N;ac_rfl)
  have hc : ringChar B ≠ 0 := by rw [ringChar.eq B p];exact hp.out.ne_zero
  obtain ⟨S,hS⟩ := A.integral_image b hc (iG hc)
  have GG := A.model_emb b hG
  have LL := A'.model_emb c hL
  refine ⟨N,?_⟩
  intro I MT ev T ZT coordT pinT modelT
  refine ⟨S,b.weights w,c.weights v,(A.emb b).range,(A'.emb c).range,b.perm,c.perm,?_⟩
  intro act CT eqs deg posT fixT simple
  refine ⟨
    ?_,hS,GG,LL,fun g i => ⟨b.wt_perm w g i,c.wt_perm v g i⟩,b.perm_ker,?_,?_,?_,?_,?_⟩
  · exact Nat.mul_pos hn (Nat.mul_pos hm Fintype.card_pos)
  · have E : (b.perm.ker : Set Γ) = (α.ker : Set Γ) := Set.ext (fun g => b.perm_ker g)
    exact E.symm ▸ hop
  · intro g i
    change pair (b.weights w (b.perm g i)) h = pair (b.weights w i) h
    have e := hpair g (b.weights w i) h
    rw [hh] at e
    rw [b.wt_perm]
    exact e
  · intro g
    refine ⟨(b.perm_ker g).trans ((hk g).trans (c.perm_ker g).symm),?_,?_,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,⟨A.α g x,rfl⟩,A.equivariant b g x⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,⟨A'.α g x,rfl⟩,invmat (σ:=c.perm) (g:=g) (A'.equivariant c g x)⟩
    · intro i j
      rw [b.wt_perm,c.wt_perm]
      exact hpair g _ _
    · intro hw
      apply (b.perm_ker g).mpr
      exact fixed_weights GG fun i => (b.wt_perm w g i).symm.trans (hw i)
  · intro d hd' t ht g hq
    have hx : d.2 ∈ Δ.image Prod.snd := by
      have hΔ : d ∈ Δ := baseH d hd'
      exact Finset.mem_image_of_mem _ hΔ
    have heq := fixed_lattice GG g β hpair b.perm (b.wt_perm w g) (x:=d.2) hq
    exact (invmat (σ:=c.perm) (g:=g) (A'.pinFixed c hx ht heq)).symm
  · intro d hd' t ht g hq
    have hx : d.1 ∈ Δ.image Prod.fst := by
      have hΔ : d ∈ Δ := baseH d hd'
      exact Finset.mem_image_of_mem _ hΔ
    have hp' (g : Γ) (x y : Xr r) : pair (β g x) (α g y) = pair x y :=
      (pair_comm _ _).trans ((hpair g y x).trans (pair_comm _ _))
    have heq := fixed_lattice LL g α hp' c.perm (c.wt_perm v g) (x:=d.1)
      (fun i => (pair_comm _ _).trans ((hq i).trans (pair_comm _ _)))
    exact A.pinFixed b hx ht heq
