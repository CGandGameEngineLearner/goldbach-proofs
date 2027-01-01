import Conjectures.LanglandsBridges.Assembly.OccurrenceLevel
namespace LiuCuspLink
open LiuOrbitLink AdjointSatake LiuTraceLink
open scoped Classical
attribute [local instance] Packet.grp Packet.av Packet.mv Packet.ah Packet.mh Packet.ad Packet.md
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

open LiuSynthesis LiuAssembly
open Liuxiv Liuxiv.AbsoluteInertia Liuxiv.FunctionFieldOpenWeil Liuxiv.WeilIntegralTopology Arithmetic
/-- The prescribed good level is the entire restricted product over U₀.
Its inclusion is proved from the local subgroups before the witness is chosen.
The discrete subgroup and the local integral subgroups are still inputs. -/
theorem adelicOccurrence {dim : ℕ} (κ L : Type) [Field κ] [Fintype κ] [Field L] [Algebra κ L]
    [Algebra (RatFunc κ) L] (p₀ : ℕ) [Fact p₀.Prime] [CharP κ p₀]
    (hglobal : IsGlobalFunctionField κ L) (U₀ : Set (GlobalFunctionFieldPlace κ L))
    (above : ∀ v : U₀, Above v.val) (cofinite : U₀ᶜ.Finite)
    (A₀ : GlobalFunctionFieldPlace κ L → Type) [∀ v, Group (A₀ v)] [∀ v, TopologicalSpace (A₀ v)]
    [∀ v, IsTopologicalGroup (A₀ v)] [∀ v, T2Space (A₀ v)] [DecidableEq (GlobalFunctionFieldPlace κ L)]
    (J₀ L₀ : ∀ v, Subgroup (A₀ v)) [Fact (∀ v, IsOpen (J₀ v : Set (A₀ v)))]
    (hJ : ∀ v, IsCompact (J₀ v : Set (A₀ v))) (good : ∀ v ∈ U₀, L₀ v = J₀ v)
    (bad : ∀ v ∉ U₀, IsOpen (L₀ v : Set (A₀ v)) ∧ IsCompact (L₀ v : Set (A₀ v)))
    (Γ : Subgroup (Adeles A₀ J₀)) [DiscreteTopology Γ]
    (charts : ↥U₀ → Chart (productLevel A₀ J₀ L₀) dim) :
    (let GroupA := Adeles A₀ J₀;
    let Level := productLevel A₀ J₀ L₀;
    ∃ b : ∀ y, ℕ → ((charts y).D →₀ ℂ),
    (∀ y j, (charts y).sat (b y j) = (charts y).M.charpoly.coeff j) ∧
    let hecke := fun y j => op Γ Level (ker Level (charts y).a (b y j))
    let q := Fintype.card κ
    ∀ (m : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (B : Fin m → M ≃ₗ[ℂ] M)
      (D : (Fin m → M) ≃ₗ[ℂ] (Fin m → M))
      (Z P : Type) [Group Z] [Group P] [Fintype P]
      (π : Z →* P) (α : MulAut Z) (a : MulAut P),
    let V := Module.Dual ℂ (Fin m → M)
    let φ : V ≃ₗ[ℂ] V := D.dualMap
    ∀ ρ : Z →* Module.End ℂ V,
    let E := fun j : ℕ => ↥(⋀[ℂ]^j V)
    let R := fun (j : ℕ) (z : Z) => exteriorPower.map j (ρ z)
    let W : (j : ℕ) → Submodule ℂ (P → E j) := fun j => ⨅ z : Z, ⨅ p : P,
      LinearMap.ker ((LinearMap.proj (R := ℂ) (φ := fun _ : P => E j) (π z * p)) -
        (R j z).comp (LinearMap.proj p))
    0 < m →
    (∀ x i, ((D ^ m) x) i = (q : ℂ)^m • B i (x i)) →
    (∀ i v (b : ℂ), v ≠ 0 → B i v = b • v → ‖b‖ = 1) →
    Function.Surjective π → (∀ z, π (α z) = a (π z)) →
    (∀ z, π z = 1 → ∃ w, π w = 1 ∧ ρ z = ρ (w * (α w)⁻¹)) →
    (∀ z v, φ (ρ z v) = ρ (α z) (φ v)) →
    Submodule.span ℂ {v : V | ∀ z, π z = 1 → ∃ b : ℂ, ρ z v = b • v} = ⊤ →
    ∀ F : ∀ j, W j ≃ₗ[ℂ] W j,
    (∀ j (f : W j) p, (F j f).val (a p) = exteriorPower.map j φ.toLinearMap (f.val p)) →
    ∀ (inv : Bool) (C : Type) [Fintype C] (length : C → ℕ) (d : ℕ),
    (∀ c, 0 < length c) →
    let S := fun j => if inv then (F j).symm.toLinearMap else (F j).toLinearMap
    let original := ∑ j ∈ Finset.range (Module.finrank ℂ V + 1),
      (-1 : ℂ)^j * LinearMap.trace ℂ (W j) (S j)
    let spectral := (q : ℂ)^d * (∏ c, ((q : ℂ)^(length c) - 1)) * original
    ∀ (K : Type) [Field K] [IsAlgClosed K] (G : Type) [Group G]
      (F : G →* G) (A B₀ : Subgroup G) (n r : ℕ) (σ : Equiv.Perm (Fin n))
      (π : G →* Multiplicative (Fin n → K)) (N : ℕ → Subgroup G)
      (I : ℕ → Type) (U V : ∀ i, Set (I i))
      (t : ∀ i, N i →* Multiplicative (I i →₀ K)),
    let c := fun (i : ℕ) (g : N i) => (t i g).toAdd
    let vert := fun S : Finset (Fin n) => fun j => if j ∈ S then (1 : K) else 0
    Function.Surjective π →
    (∀ g j, (π (F g)).toAdd (σ j) = (π g).toAdd j ^ q) →
    A ≤ π.ker → B₀ ≤ π.ker → (∀ g ∈ A, F g ∈ A) → (∀ g ∈ B₀, F g ∈ B₀) →
    N 0 = π.ker → N r = ⊥ → Antitone N →
    (∀ i, i < r → ∀ g : G, ∀ h ∈ N i, g*h*g⁻¹*h⁻¹ ∈ N (i+1)) →
    (∀ i, i < r → ∀ g : N i, (c i g = 0 ↔ g.val ∈ N (i+1))) →
    (∀ i, i < r → ∀ g : N i, ∃ h : N i, h.val = F g.val ∧ ∀ j, c i h j = (c i g j)^q) →
    (∀ i, i < r → U i ∪ V i = Set.univ) →
    (∀ i, i < r → ∀ x : I i →₀ K,
      ((∃ g : N i, g.val ∈ A ∧ c i g = x) ↔ (x.support : Set (I i)) ⊆ U i) ∧
      ((∃ g : N i, g.val ∈ B₀ ∧ c i g = x) ↔ (x.support : Set (I i)) ⊆ V i)) →
    ∀ (k : Type) [NontriviallyNormedField k] [IsAlgClosed k] [CharZero k] (ι : k ≃+* ℂ),
    let S := Finset (Fin n)
    let sign := fun s : S => (-1 : k) ^
      ((s.product s).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card
    let Op := Σ d : ℕ, Module.End k (Fin d → k)
    let W := fun x : Op => Fin x.1 → k
    let Gr := Bool → Op
    let tr := fun x : Gr => LinearMap.trace k (W (x false)) (x false).2 -
      LinearMap.trace k (W (x true)) (x true).2
    let shift := fun (s : S) (p : Bool) => if Even s.card then p else !p
    ∀ (T : ℕ → Gr) (B : ℕ → Gr) (M : S → Gr),
    (∀ p, (T 0 p).1 = 0) →
    (∀ j, j ≤ n →
      ∃ (a : ∀ p, W (T j p) →ₗ[k] W (T (j+1) p))
        (b : ∀ p, W (T (j+1) p) →ₗ[k] W (B j p))
        (c : ∀ p : Bool, W (B j p) →ₗ[k] W (T j (!p))),
        ∀ p, Function.Exact (a p) (b p) ∧ Function.Exact (b p) (c p) ∧
          Function.Exact (c p) (a (!p)) ∧
          (T (j+1) p).2.comp (a p) = (a p).comp (T j p).2 ∧
          (B j p).2.comp (b p) = (b p).comp (T (j+1) p).2 ∧
          (T j (!p)).2.comp (c p) = (c p).comp (B j p).2) →
    (∀ j, j ≤ n → ∀ p,
      ∃ (i : ∀ s : S, W (M s (shift s p)) →ₗ[k] W (B j p))
        (r : ∀ s : S, W (B j p) →ₗ[k] W (M s (shift s p))),
        (∑ s ∈ Finset.univ.filter (fun s : S => s.card = j), (i s).comp (r s)) = 1 ∧
        (∀ s, s.card = j → (r s).comp (i s) = 1) ∧
        (∀ s t : S, s.card = j → t.card = j → s ≠ t → (r t).comp (i s) = 0) ∧
        (∀ s : S, s.card = j → ∀ x, (B j p).2 (i s x) ∈ LinearMap.range (i (s.image σ))) ∧
        (∀ s : S, s.card = j → s.image σ = s →
          (B j p).2.comp (i s) = sign s • ((i s).comp (M s (shift s p)).2))) →
    ∀ (value : G → Orbit Γ Level) (stalk : Orbit Γ Level → Gr),
    (∀ s : S, s.image σ = s → ∀ g, F g = g → (π g).toAdd = vert sᶜ →
      ∀ b : Bool, ∃ E : W (stalk (value g) b) ≃ₗ[k] W (M s b),
        ∀ x, E ((stalk (value g) b).2 x) = (M s b).2 (E x)) →
    ι (tr (T (n+1))) = spectral →
    let f := fun x => tr (stalk x)
    let Δ := Fundamental U₀
    let F := openFrob p₀ hglobal U₀ above
    let deg := fun v : U₀ => v.val.degree
    let W := onOpen κ L p₀ U₀
    let incl : W →* Δ := (onOpen κ L p₀ U₀).subtype
    ∀ (P Z H : Type) [PartialOrder P] [WellFoundedLT P]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      (rows : Rows k ι Γ Level P Z)
      (δ : Δ →* H) (_hδ : Continuous δ)
      (ad : H →* Matrix (Fin dim) (Fin dim) k) (_had : Continuous ad)
      (ell : ℕ) [Fact ell.Prime] [NormedAlgebra (Padic ell) k] [Algebra.IsAlgebraic (Padic ell) k]
         (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)]
         [∀ p, Algebra.FiniteType ℂ (R p)] (a : ∀ p, ↥U₀ → ℕ → R p)
         (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (Z → ℂ)),
    let U := ad.comp δ
    let coeff := fun y j => ι ((U (F y)).charpoly.coeff j)
    let ct := fun p (h : Orbit Γ Level → ℂ) z => ∑ i, ι (rows.wt p z i) * h (rows.arg p z i)
    let lower := fun p h => ∀ q, q < p → ct q h = 0
    (∀ W : Submodule k (Fin dim → k), (∀ g x, x ∈ W → (U g).mulVec x ∈ W) →
         ∃ W' : Submodule k (Fin dim → k), (∀ g x, x ∈ W' → (U g).mulVec x ∈ W') ∧ IsCompl W W') →
       (∀ x, (∀ g, (U g).mulVec x = x) → x = 0) →
    (∀ y j, j ≤ dim → ∀ v, (Function.support v).Finite →
      pair Γ Level (ι ∘ f) (hecke y j v) = coeff y j * pair Γ Level (ι ∘ f) v) →
       (∀ p y j h, j ≤ dim → lower p h →
         lower p (hecke y j h) ∧ ct p (hecke y j h) = act p (a p y j) (ct p h)) →
       (∀ p (χ : R p →ₐ[ℂ] ℂ), ∃ (A : Δ →* Matrix (Fin dim) (Fin dim) k) (u : Fin dim → kˣ)
         (S : Set ↥U₀) (y₀ : ↥U₀) (v : Fin dim → k),
         Continuous A ∧ Dense {g : Δ | ∃ y ∈ S, ∃ h : Δ, g = h * F y * h⁻¹} ∧ y₀ ∈ S ∧
         (A (F y₀)).IsUpperTriangular ∧
         (∀ g i j, A g i j ≠ 0 → u i = u j) ∧
         v ≠ 0 ∧ (∀ g, (A g).mulVec v = v) ∧ (∀ i, v i ≠ 0 → u i = 1) ∧
         ∀ y ∈ S, ∀ j, j ≤ dim → χ (a p y j) =
           ι (((Matrix.diagonal fun i => (u i : k) ^ deg y) * A (F y)).charpoly.coeff j)) →
    ∀ (Coord : Type) [CommRing Coord] [HopfAlgebra k Coord] [Algebra.FiniteType k Coord]
      (J : Ideal Coord) [J.IsHopfIdeal k] (E : H ≃* WithConv (Coord →ₐ[k] k))
      (_regular : ∀ x : Coord, Continuous (fun h => (E h).ofConv x))
      (Diagram : Type) [Group Diagram] [Finite Diagram]
      (pr : H →* Diagram) (_onto : Function.Surjective pr)
      (_kernel : ∀ h : H, h ∈ pr.ker ↔ ∀ x ∈ J, (E h).ofConv x = 0),
    ∃ (l : ℕ) (mat : H →* Matrix (Fin l) (Fin l) k) (o : Fin l),
      Function.Injective mat ∧ Continuous mat ∧
      (∀ h : H, h ∈ pr.ker ↔ ∀ j, j ≠ o → mat h o j = 0) ∧
      (∀ I : Type, allTests mat pr.ker I = intrinsicTests E pr.ker I) ∧
    let test := fun n => allTests mat pr.ker (Fin n)
    ∀ (opAll : ∀ I : Type, [Finite I] → ↥(allTests mat pr.ker I) → (I → Δ) → Module.End k rows.space)
      (_relabel : ∀ (I : Type) [Finite I] (n : ℕ) (e : I ≃ Fin n) u t,
        opAll I u t = opAll (Fin n) (changeLegs e u) (t ∘ e.symm)),
    let A := fun n => opAll (Fin n)
    ∀ (p : ∀ n, ↥(test n) → Packet (W := Fin n → W) (⊤ : Submodule k (Orbit Γ Level →₀ k)))
    (_comm : ∀ n u l v g h, Function.Commute (A n u g) (A l v h))
    (_cont : ∀ n u v y, Continuous (fun g => (A n u g v).val y))
    (_onPoint : ∀ n u y, (p n u).P (p n u).a₀ (Finsupp.single y 1) = f y / (mass Γ Level y : k))
    (_prescribed : ∀ n (u : ↥(test n)) (w : Fin n → W),
      u.val (δ ∘ (incl ∘ w)) = (p n u).ξ ((p n u).δ w (p n u).x))
    (_realize : ∀ n u (w : Fin n → W) (g : (p n u).G), (p n u).q g = w → ∀ h : rows.space,
      ∃ dim : (p n u).D, (p n u).sp dim = (p n u).R g ((p n u).sp ((p n u).cr (rows.encode h))) ∧
        (p n u).an dim = rows.encode (A n u (incl ∘ w) h)),
    ∃ h : rows.space, leftFunction h.val ≠ 0 ∧ IsCompact (Function.support (leftFunction h.val)) ∧
      (∀ a ∈ level A₀ J₀ U₀, ∀ g, leftFunction h.val (QuotientGroup.mk (g*a)⁻¹) = leftFunction h.val (QuotientGroup.mk g⁻¹)) ∧
      (∀ v ∈ U₀, ∀ a ∈ J₀ v, ∀ g, leftFunction h.val (QuotientGroup.mk (g * RestrictedProduct.mulSingle J₀ v a)⁻¹) = leftFunction h.val (QuotientGroup.mk g⁻¹)) ∧
      (∃ L : Subgroup GroupA, IsOpen (L : Set GroupA) ∧ IsCompact (L : Set GroupA) ∧ Level ≤ L ∧
        ∀ a ∈ L, ∀ g, leftFunction h.val (QuotientGroup.mk (g*a)⁻¹) = leftFunction h.val (QuotientGroup.mk g⁻¹)) ∧
      (∀ q z, ∑ i, rows.wt q z i * leftFunction h.val
        (QuotientGroup.mk ((rows.arg q z i).out)⁻¹) = 0) ∧
      ∀ (I : Type) [Finite I] (u : ↥(allTests mat pr.ker I)) (t : I → Δ),
        leftFunction (opAll I u t h).val = u.val (δ ∘ t) • leftFunction h.val) := by
  intro GroupA Level
  obtain ⟨ho,hk⟩ := product_compact A₀ J₀ L₀ U₀ hJ cofinite good bad
  have fin := finiteMassOfCompact Γ Level hk
  obtain ⟨b,sat,go⟩ := arithmeticOccurrence κ L p₀ hglobal U₀ above charts fin
  refine ⟨b,sat,?_⟩
  intro hecke q m M₀ _ _ _ B D Z P _ _ _ π₀ α a V₀ φ ρ E R W₀ hm power pure onto diagram lang conjugate span F₀ act inv C _ length d pos S₀ original spectral
    K _ _ G _ F Ar B₀ n r σ π N I U V t c vert onto' frob subA subB fa fb n0 nr anti radicalComm ker fr cover lifts
    k _ _ _ ι S sign Op W Gr tr shift T layers M start cycles pieces value stalk compare specialize f
    Δ Frob deg Weil incl P' Z' H _ _ _ _ _ rows δ hδ ad had ell _ _ _ R' _ _ _ params action
    repr coeff ct lower ss invFixed dual transfer boundary Coord _ _ _ J _ iso reg Diagram _ _ pr sur kernel
  obtain ⟨l,mat,o,inj,cont,stab,all,rest⟩ := go m M₀ B D Z P π₀ α a ρ hm power pure onto diagram lang conjugate span
    F₀ act inv C length d pos K G F Ar B₀ n r σ π N I U V t onto' frob subA subB fa fb n0 nr anti radicalComm ker fr cover lifts
    k ι T layers M start cycles pieces value stalk compare specialize P' Z' H rows δ hδ ad had ell R' params action
    hk ho ss invFixed dual transfer boundary Coord J iso reg Diagram pr sur kernel
  refine ⟨l,mat,o,inj,cont,stab,all,?_⟩
  intro test opAll relabel Aop packets comm cnt point prescribed realize
  obtain ⟨h,hn,hs,hl,hp,he⟩ := rest opAll relabel packets comm cnt point prescribed realize
  obtain ⟨M₁,opn,compact,le,fix⟩ := hl
  exact ⟨h,hn,hs,fun a ha => fix a (le (goodLevelSub U₀ good ha)),
    fun v hv a ha => fix _ (le (goodLocalSub U₀ good v hv a ha)),⟨M₁,opn,compact,le,fix⟩,hp,he⟩

#print axioms adelicOccurrence
end LiuCuspLink
