import Conjectures.Langlands.LocalRamifiedUnitaryIntertwiningHigherRankV4.Plancherel

set_option maxHeartbeats 3800000 in
theorem Conjectures.Langlands.LocalRamifiedUnitaryIntertwiningHigherRankV4 :
∀ (k : Type) [Field k] [Fintype k] (hodd : Fintype.card k % 2 = 1)
  (K : Type) [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K]
  (hdeg : Module.finrank (LaurentSeries k) K = 2) [Algebra.IsSeparable (LaurentSeries k) K]
  (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (n : ℕ) (hn2 : 2 ≤ n),
let F := LaurentSeries k
let q : ℕ := Fintype.card k
let O_F : Subring F := LaurentSeries.powerSeries_as_subring k
let O_K : Subring K := (integralClosure O_F K).toSubring
let J : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (fun i j => if i.1 + j.1 = n + 1 then (1 : K) else 0)
let U : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 2)) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * J * g.val = J }
let K0 : Subgroup U := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap U.subtype
let Jn : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => if i.1 + j.1 + 1 = n then (1 : K) else 0)
let Un : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * Jn * g.val = Jn }
let Un0 : Subgroup Un := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap Un.subtype
let IsOpenUn : Subgroup Un → Prop := fun L =>
  L ≤ Un0 ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ h : Un, h ∈ Un0 →
    (∀ i j : Fin n, ∃ y ∈ O_K, h.1.val i j - (if i = j then 1 else 0) = (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → h ∈ L
let IsOpenU : Subgroup U → Prop := fun Kf =>
  Kf ≤ K0 ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ h : U, h ∈ K0 →
    (∀ i j : Fin (n + 2), ∃ y ∈ O_K, h.1.val i j - (if i = j then 1 else 0) = (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → h ∈ Kf
let P : Subgroup U := Subgroup.closure { g : U | ∀ i : Fin (n + 2), 0 < i.1 → g.1.val i ⟨0, Nat.zero_lt_succ _⟩ = 0 }
let midIdx : Fin n → Fin (n + 2) := fun i => ⟨i.1 + 1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n + 1))⟩
let N : Subgroup U := Subgroup.closure { g : U | g ∈ P ∧ (∀ i : Fin (n + 2), g.1.val i i = 1) ∧
  (∀ i j : Fin n, i ≠ j → g.1.val (midIdx i) (midIdx j) = 0) }
let N0 : Subgroup N := K0.comap N.subtype
let normK : Kˣ → ℝ := fun a =>
  let x : F := Algebra.norm F (a : K)
  (q : ℝ) ^ (-(WithTop.untop (HahnSeries.orderTop x) (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))
let isLevi : U → Kˣ → Un → Prop := fun m a h =>
  m.1.val ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = (a : K) ∧
  m.1.val ⟨n + 1, Nat.lt_succ_self _⟩ ⟨n + 1, Nat.lt_succ_self _⟩ = (σ (a : K))⁻¹ ∧
  (∀ i j : Fin n, m.1.val (midIdx i) (midIdx j) = h.1.val i j) ∧
  (∀ i j : Fin (n + 2), (i.1 = 0 ∧ j.1 ≠ 0) ∨ (i.1 ≠ 0 ∧ j.1 = 0) ∨ (i.1 = n + 1 ∧ j.1 ≠ n + 1) ∨ (i.1 ≠ n + 1 ∧ j.1 = n + 1) → m.1.val i j = 0)
let isW0 : U → Prop := fun w =>
  ∀ i j : Fin (n + 2), w.1.val i j =
    if (i.1 = 0 ∧ j.1 = n + 1) ∨ (i.1 = n + 1 ∧ j.1 = 0) ∨ (0 < i.1 ∧ i.1 < n + 1 ∧ i = j) then 1 else 0
∀ (χ : Kˣ →* ℂˣ),
  (∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1) →
  (∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ, (∃ y ∈ O_K, (a : K) = 1 + (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → χ a = 1) →
∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Un →* (V ≃ₗ[ℂ] V)),
  let IsSmoothDual : (V →ₗ[ℂ] ℂ) → Prop := fun φ =>
    ∃ L : Subgroup Un, IsOpenUn L ∧ ∀ h ∈ L, ∀ w : V, φ (τ h w) = φ w
  (∀ v : V, ∃ L : Subgroup Un, IsOpenUn L ∧ ∀ h ∈ L, τ h v = v) →
  (∀ L : Subgroup Un, IsOpenUn L →
    Module.Finite ℂ (↥((⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)) : Submodule ℂ V))) →
  (Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ h : Un, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∃ B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ), (∀ v : V, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0) ∧
    (∀ h : Un, ∀ v w : V, B (τ h v) (τ h w) = B v w)) →
  (∀ (v : V) (φ : V →ₗ[ℂ] ℂ), IsSmoothDual φ → Set.Finite { c : Un ⧸ Un0 | φ (τ (Quotient.out c) v) ≠ 0 }) →
∀ (w0 : U), isW0 w0 →
let FlatSec : (Kˣ →* ℂˣ) → (ℂ → U → V) → Prop := fun ψ f =>
  (∃ Kf : Subgroup U, IsOpenU Kf ∧ ∀ s : ℂ, ∀ g : U, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
  (∀ s : ℂ, ∀ (m : U) (a : Kˣ) (h : Un), isLevi m a h → ∀ u ∈ N, ∀ g : U,
    f s (m * u * g) = ((ψ a : ℂ) * ((normK a : ℂ) ^ (s + (((n + 1 : ℕ) : ℂ) / 2)))) • τ h (f s g)) ∧
  (∀ s₁ s₂ : ℂ, ∀ h ∈ K0, f s₁ h = f s₂ h)
let χdual : Kˣ →* ℂˣ :=
  { toFun := fun a => (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
let IsIntertwiner : (Kˣ →* ℂˣ) → Polynomial ℂ → ((ℂ → U → V) → (ℂ → U → V)) → Prop := fun ψ Q M =>
  ∀ f : ℂ → U → V, FlatSec ψ f →
    (∃ Kf : Subgroup U, IsOpenU Kf ∧ (∀ s g, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → ∀ g : U,
        let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
        let vol : ℂ := ((Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℂ) / (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℂ))
        ∀ φ : V →ₗ[ℂ] ℂ, IsSmoothDual φ →
          Summable (fun u : N ⧸ Ng => vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
          φ (M f s g) = ∑' u : N ⧸ Ng, vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
    (∀ g : U, ∀ φ : V →ₗ[ℂ] ℂ, IsSmoothDual φ →
      ∃ (kfg : ℤ) (Pfg : Polynomial ℂ),
        (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
          φ (M f s g) = ((q : ℂ) ^ (-s)) ^ kfg * (Polynomial.eval ((q : ℂ) ^ (-s)) Pfg / Polynomial.eval ((q : ℂ) ^ (-s)) Q)) ∧
        (∀ s₀ : ℂ, s₀.re = 0 →
          Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Pfg + 1))
∃ (Q : Polynomial ℂ) (M Mdual : (ℂ → U → V) → (ℂ → U → V)) (kγ : ℤ) (Pγ Qγ : Polynomial ℂ),
  Q ≠ 0 ∧ Pγ ≠ 0 ∧ Qγ ≠ 0 ∧
  IsIntertwiner χ Q M ∧
  IsIntertwiner χdual Q Mdual ∧
  (∀ f : ℂ → U → V, FlatSec χ f →
    ∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
      Polynomial.eval ((q : ℂ) ^ s) Q ≠ 0 → Polynomial.eval ((q : ℂ) ^ (-s)) Qγ ≠ 0 →
      ∀ f' : ℂ → U → V, FlatSec χdual f' → (∀ h ∈ K0, f' (-s) h = M f s h) →
        ∀ g : U, Mdual f' (-s) g =
          (((q : ℂ) ^ (-s)) ^ kγ * (Polynomial.eval ((q : ℂ) ^ (-s)) Pγ / Polynomial.eval ((q : ℂ) ^ (-s)) Qγ)) • f s g) := by
  intro k _ _ hodd K _ _ _ hdeg _ σ hσ n hn F q O_F O_K J U K0 Jn Un Un0
    IsOpenUn IsOpenU P midIdx N N0 normK isLevi isW0 χ hχ hχs V _ _ τ
    IsSmoothDual sm adm irr hB cpt w0 hw FlatSec χdual IsIntertwiner
  obtain ⟨Q,M,D,hQ,dl,dr,hM,hD⟩ :=
    HigherRank.rational_pair_v4 k hodd K hdeg σ hσ n hn χ hχ hχs V τ sm adm irr hB cpt w0 hw
  obtain ⟨H,hp,hinv⟩ := hB
  have hψ : ∀ a, χdual a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹ := fun _ => rfl
  obtain ⟨j,γ,R,hγ,hR,he⟩ := UnitaryV4.pl_scalar (σ := σ) (n := n) (τ := τ)
    (w := w0) (χ := χ) (ψ := χdual) (Q := Q) (M := M) (M' := D)
    hodd hdeg hσ hw H hp hinv sm adm cpt irr hχ hψ hχs hQ dl dr hM hD
  exact ⟨Q,M,D,j,γ,R,hQ,hγ,hR,hM,hD,he⟩
