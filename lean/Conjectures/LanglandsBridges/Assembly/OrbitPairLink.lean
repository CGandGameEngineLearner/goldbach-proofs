import Conjectures.LanglandsBridges.V3OccurPartialFrobeniusOrbitSupertrace
import Conjectures.LanglandsBridges.V3PairOrbitToHeckeFiniteExcursion
import Conjectures.LanglandsBridges.DanusDenseExcursionEigenline

/-! Conditional interface for Liu, liuxiv:2612.0205v3, Proposition 25.2, Steps 3–7.
This module does not construct a geometric Hecke family. It derives the dense-set
functional equation rather than assuming it. It uses no inverse for specialization
on the entire generic fibre. -/

open Conjectures.LanglandsBridges
namespace LiuOrbitLink
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {k : Type} [Field k] [CharZero k]

/-- Local two-step chart. No orbit bijection, stabilizer comparison,
trace rotation identity or functional equation is part of the input. -/
structure Rotation {Y H A : Type} [AddCommGroup H] [Module k H] [AddCommGroup A] [Module k A]
    (pt : Y → H) (w : Y → Module.Dual k A) (g : Module.End k H) where
  U : Type
  V : Type
  [gu : Group U]
  [gv : Group V]
  X₁ : Type
  X₂ : Type
  [act₁ : MulAction (U × V) X₁]
  [act₂ : MulAction (U × V) X₂]
  σ : MulAut U
  τ : MulAut V
  F : X₁ ≃ X₁
  I : Type
  J : Type
  l : X₁ × X₂ → I
  r : X₂ × X₁ → J
  s : I → X₁ × X₂
  t : J → X₂ × X₁
  frob : ∀ a : U × V, ∀ x, F (a • x) = (σ a.1, τ a.2) • F x
  ls : Function.RightInverse s l
  rt : Function.RightInverse t r
  left : ∀ p q, l p = l q ↔ ∃ a : U × V, (a • p.1, (σ a.1, a.2) • p.2) = q
  right : ∀ p q, r p = r q ↔ ∃ a : U × V, (a • p.1, (a.1, τ a.2) • p.2) = q
  finite : ∀ p : X₁ × X₂, {a : U × V | (a • p.1, (σ a.1, a.2) • p.2) = p}.Finite
  src : I → Y
  dst : J → Y
  span : Submodule.span k (Set.range (pt ∘ src)) = ⊤
  action : ∀ p, g (pt (src (l p))) = pt (dst (r (p.2, F p.1)))
  m : Bool → ℕ
  n : Bool → ℕ
  P : ∀ j, (Matrix (Fin (m j)) (Fin (m j)) k)ˣ
  Q : ∀ j, (Matrix (Fin (n j)) (Fin (n j)) k)ˣ
  f : ∀ j, X₁ → Matrix (Fin (n j)) (Fin (m j)) k
  b : ∀ j, X₂ → A →ₗ[k] Matrix (Fin (m j)) (Fin (n j)) k
  b' : ∀ j, X₂ → A →ₗ[k] Matrix (Fin (m j)) (Fin (n j)) k
  step : ∀ j x, f j (F x) * (P j).val = (Q j).val * f j x
  srcTrace : ∀ (p : X₁ × X₂) a, w (src (l p)) a =
    (let z := fun j => Matrix.trace (((P j)⁻¹).val * b j p.2 a * f j p.1)
     (z false - z true) / ({h : U × V | (h • p.1, (σ h.1, h.2) • p.2) = p}.ncard : k))
  dstTrace : ∀ (p : X₂ × X₁) a, w (dst (r p)) a =
    (let z := fun j => Matrix.trace (((Q j)⁻¹).val * f j p.2 * b' j p.1 a)
     (z false - z true) / ({h : U × V | (h • p.1, (h.1, τ h.2) • p.2) = p}.ncard : k))

attribute [local instance] Rotation.gu Rotation.gv Rotation.act₁ Rotation.act₂

/-- Finite Hecke lattices, not finite-dimensionality over the coefficient field. -/
def HF {J E : Type} [AddCommGroup E] [Module k E] (O : Subring k)
    (T : J → Module.End k E) (v : E) : Prop :=
  ∃ M : Submodule O E, M.FG ∧ v ∈ M ∧ ∀ j x, x ∈ M → T j x ∈ M

structure Packet {W X : Type} [Group W] (C : Submodule k (X →₀ k)) where
  G : Type
  [grp : Group G]
  Z : Type
  Y : Type
  N : Type
  J : Type
  V : Type
  [av : AddCommGroup V]
  [mv : Module k V]
  H : Type
  [ah : AddCommGroup H]
  [mh : Module k H]
  D : Type
  [ad : AddCommGroup D]
  [md : Module k D]
  O : Subring k
  S : Set G
  T : Set G
  q : G →* W
  R : G →* Module.End k H
  ρ : Z → W →* Module.End k V
  δ : W →* Module.End k V
  A : Submodule k (Z → Module.Dual k V)
  B : Submodule k (Z → k)
  x : V
  ξ : Module.Dual k V
  a₀ : B
  π : (Y →₀ k) →ₗ[k] H
  rel : N → Y →₀ k
  w : Y → Module.Dual k A
  P : B →ₗ[k] Module.Dual k (X →₀ k)
  cr : (X →₀ k) →ₗ[k] D
  an : D →ₗ[k] (X →₀ k)
  sp : D →ₗ[k] H
  TC : J → Module.End k (X →₀ k)
  TD : J → Module.End k D
  TH : J → Module.End k H
  y₀ : Y → D
  lift : Y → Y →₀ k
  unit : X → Y →₀ k
  onto : Function.Surjective q
  gen : Subgroup.closure (S ∪ T) = ⊤
  pre : ∀ u : W, ∀ a : A, ∃ b : A, ∀ z, b.val z = (a.val z).comp (ρ z u)
  surj : Function.Surjective π
  ker : LinearMap.ker π = Submodule.span k (Set.range rel)
  zero : ∀ n (a : A), (rel n).sum (fun i c => c * w i a) = 0
  geom : ∀ g ∈ T, ∀ a : A, ∃ a' : A, (∀ z, a'.val z = (a.val z).comp (ρ z (q g))) ∧
    ∀ i, ∃ h, π h = R g (π (Finsupp.single i 1)) ∧ h.sum (fun i c => c * w i a) = w i a'
  chart : ∀ g, g ∈ S → Rotation (k := k) (H := H) (A := ↥A) (fun i => π (Finsupp.single i 1)) w (R g)
  coeff : ∀ g (hg : g ∈ S) (a : A), ∃ a' : A, (∀ z, a'.val z = (a.val z).comp (ρ z (q g))) ∧
    ∀ j y, (chart g hg).b' j y a = (chart g hg).b j y a'
  create : ∀ a : A, ∃ b : B, (∀ z, b.val z = a.val z x) ∧
    ∀ i, π (unit i) = sp (cr (Finsupp.single i 1)) ∧
      (unit i).sum (fun j c => c * w j a) = P b (Finsupp.single i 1)
  span : Submodule.span k (Set.range y₀) = ⊤
  annihilate : ∀ b : B, ∃ a : A, (∀ z, a.val z = b.val z • ξ) ∧
    ∀ y, π (lift y) = sp (y₀ y) ∧ (lift y).sum (fun i c => c * w i a) = P b (an (y₀ y))
  support : ∀ z, a₀.val z ≠ 0 → ∃ u : V ≃ₗ[k] V, u x = x ∧ (∀ v, ξ (u v) = ξ v) ∧
    ∀ g v, ρ z g (u v) = u (δ g v)
  hf : ∀ h : C, HF O TC h.val
  crT : ∀ j h, cr (TC j h) = TD j (cr h)
  spT : ∀ j d, sp (TD j d) = TH j (sp d)
  moveT : ∀ j g h, R g (TH j h) = TH j (R g h)
  liftT : ∀ h, HF O TH h → ∃! d : D, HF O TD d ∧ sp d = h
  preserve : ∀ g (h : C) d, HF O TD d → sp d = R g (sp (cr h.val)) → an d ∈ C

attribute [local instance] Packet.grp Packet.av Packet.mv Packet.ah Packet.mh Packet.ad Packet.md

variable {W X : Type} [Group W] {C : Submodule k (X →₀ k)}

theorem Packet.pair (p : Packet (W := W) C) (g : p.G) (h : C) (d : p.D)
    (hd : p.sp d = p.R g (p.sp (p.cr h.val))) :
    p.P p.a₀ (p.an d) = p.ξ (p.δ (p.q g) p.x) * p.P p.a₀ h.val := by
  classical
  have bridge := V3PairOrbitToHeckeFiniteExcursion k p.G W p.Z X p.Y p.N p.V p.H p.D p.J
    p.O p.S p.T p.q p.R p.ρ p.δ p.A p.B p.x p.ξ p.a₀ p.π p.rel p.w p.P C p.cr p.an p.sp
    p.TC p.TD p.TH p.y₀ p.lift p.unit p.onto p.gen p.pre p.surj p.ker p.zero p.geom
  have allData := bridge (by
    intro γ hγ
    let c := p.chart γ hγ
    obtain ⟨e,_,he,_,_,hst,_⟩ := V3OccurPartialFrobeniusOrbitSupertrace k c.U c.V c.X₁ c.X₂ c.I c.J
      c.σ c.τ c.F c.l c.r c.s c.t c.frob c.ls c.rt c.left c.right c.finite
    let L := fun t : c.X₁ × c.X₂ => {a : c.U × c.V | (a • t.1, (c.σ a.1, a.2) • t.2) = t}
    let R := fun t : c.X₂ × c.X₁ => {a : c.U × c.V | (a • t.1, (a.1, c.τ a.2) • t.2) = t}
    let rot := fun i : c.I => ((c.s i).2, c.F (c.s i).1)
    have er (i) : e i = c.r (rot i) := (congrArg e (c.ls i)).symm.trans (he (c.s i))
    refine ⟨c.I,c.J,e,c.src,c.dst,(fun i => (L (c.s i)).ncard),(fun j => (R (c.t j)).ncard),
      (fun _ => c.m),(fun _ => c.n),(fun _ => c.P),(fun _ => c.Q),
      (fun i j => c.f j (c.s i).1),(fun i j => c.f j (c.F (c.s i).1)),
      (fun i j => c.b j (c.s i).2),(fun i j => c.b' j (c.s i).2),?_,?_,?_,?_,?_,?_,?_⟩
    · exact c.span
    · intro i
      rw [er]
      simpa only [c.ls i] using c.action (c.s i)
    · intro i
      obtain ⟨u,_⟩ := hst (c.s i) (c.t (e i)) (by rw [c.ls i,c.rt])
      refine ⟨Set.ncard_pos (c.finite (c.s i)) |>.mpr ?_, Set.ncard_congr' u⟩
      refine ⟨1, ?_⟩
      simp only [Set.mem_ofPred_eq, Prod.fst_one, Prod.snd_one, map_one, one_smul]
      exact Prod.ext rfl (one_smul (c.U × c.V) _)
    · intro i a
      simpa only [c.ls i] using c.srcTrace (c.s i) a
    · intro i a
      have mass : (R (rot i)).ncard = (R (c.t (e i))).ncard := by
        obtain ⟨u,_⟩ := hst (c.s i) (rot i) (he (c.s i))
        obtain ⟨v,_⟩ := hst (c.s i) (c.t (e i)) (by rw [c.ls i,c.rt])
        exact Set.ncard_congr' (u.symm.trans v)
      have h := c.dstTrace (rot i) a
      rw [← er i] at h
      dsimp only
      rw [← mass]
      exact h
    · exact fun i j => c.step j (c.s i).1
    · intro a
      obtain ⟨a',ha,hb⟩ := p.coeff γ hγ a
      exact ⟨a',ha,fun i j => hb j (c.s i).2⟩)
    p.create p.span p.annihilate p.support p.hf p.crT p.spT p.moveT p.liftT p.preserve
  obtain ⟨U,⟨_,_,Edata⟩,_⟩ := allData.2
  obtain ⟨E,⟨_,eig,indep,_⟩,_⟩ := Edata
  exact (indep g h d hd).trans (eig g h)

#print axioms Packet.pair

/-- One nonzero vector for all indices and all tuples. The prescribed values are
fixed before the vector is chosen. `realize` identifies the concrete operators by
creation, specialization, transport and annihilation, not by an eigen-equation. -/
theorem jointFromOrbits [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    {PiG I : Type} [TopologicalSpace PiG] (e : k ≃+* ℂ) (ι : W → PiG) (r : I → ℕ)
    (U : Submodule k (X → k)) [FiniteDimensional k U]
    (j : U →ₗ[k] C) (hj : ∀ h y, (j h).val y = h.val y)
    (f : U) (D : Finset X) (m : X → ℕ)
    (A : ∀ i, (Fin (r i) → PiG) → Module.End k U)
    (c : ∀ i, (Fin (r i) → PiG) → k)
    (p : ∀ i, Packet (W := Fin (r i) → W) C)
    (dense : DenseRange ι) (nf : f ≠ 0) (supp : ∀ y, f.val y ≠ 0 → y ∈ D)
    (mass : ∀ y ∈ D, 0 < m y) (starf : (fun y => e.symm (star (e (f.val y)))) ∈ U)
    (comm : ∀ i l g h, Function.Commute (A i g) (A l h))
    (cont : ∀ i v y, Continuous (fun g => (A i g v).val y))
    (cc : ∀ i, Continuous (c i))
    (onPoint : ∀ i y, (p i).P (p i).a₀ (Finsupp.single y 1) = f.val y / (m y : k))
    (prescribed : ∀ i (w : Fin (r i) → W), c i (ι ∘ w) = (p i).ξ ((p i).δ w (p i).x))
    (realize : ∀ i (w : Fin (r i) → W) (g : (p i).G), (p i).q g = w → ∀ h : U,
      ∃ d : (p i).D, (p i).sp d = (p i).R g ((p i).sp ((p i).cr (j h).val)) ∧
        (p i).an d = (j (A i (ι ∘ w) h)).val) :
    let L := fun h : U => ∑ y ∈ D, h.val y * f.val y / (m y : k)
    (∃ h, L h ≠ 0) ∧ (∀ i t h, L (A i t h) = c i t * L h) ∧
      ∃ h : U, h ≠ 0 ∧ ∀ i t, A i t h = c i t • h := by
  classical
  intro L
  have ev (i : I) (h : U) : (p i).P (p i).a₀ (j h).val = L h := by
    let F : Module.Dual k (X →₀ k) := {
      toFun := fun z => ∑ y ∈ D, z y * f.val y / (m y : k)
      map_add' := by intro u v; simp [add_mul,add_div,Finset.sum_add_distrib]
      map_smul' := by intro a z; simp [Finset.mul_sum,mul_assoc,mul_div_assoc] }
    have eq : (p i).P (p i).a₀ = F := by
      ext y
      change (p i).P (p i).a₀ (Finsupp.single y 1) = F (Finsupp.single y 1)
      rw [onPoint]
      change _ = ∑ z ∈ D, Finsupp.single y (1 : k) z * f.val z / (m z : k)
      by_cases hy : y ∈ D
      · rw [Finset.sum_eq_single_of_mem y hy]
        · simp
        · intro z _ hz; simp [Finsupp.single_apply,Ne.symm hz]
      · have hz : f.val y = 0 := by_contra fun hn => hy (supp y hn)
        rw [hz,zero_div]
        symm
        exact Finset.sum_eq_zero fun z h => by
          have ne : y ≠ z := by rintro rfl; contradiction
          simp [Finsupp.single_apply,ne]
    rw [eq]
    change (∑ y ∈ D, (j h).val y * f.val y / (m y : k)) = L h
    simp only [hj,L]
  refine DanusDenseExcursionEigenline k X W PiG I e ι r U f D m A c dense nf supp mass starf comm cont cc ?_
  intro i w h
  obtain ⟨g,hg⟩ := (p i).onto w
  obtain ⟨d,hd,ha⟩ := realize i w g hg h
  have law := (p i).pair g (j h) d hd
  rw [ha,hg,ev,ev,← prescribed] at law
  exact law

#print axioms jointFromOrbits
end
end LiuOrbitLink
