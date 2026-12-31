import Conjectures.LanglandsBridges.Assembly.TopLayer
namespace V1Assembly
open scoped Classical
set_option maxHeartbeats 3000000
def TangentLaw : Prop := (by
  classical
  exact
    ∀ (k R S G H : Type) [Field k] [CommRing R] [Algebra k R] [CommRing S] [Group G] [Group H]
      (n q : ℕ) (τ : k →ₗ[k] R) (red : R →+* S) (fr : R →+* R)
      (p : G →* H) (φ : G →* G) (ρ : G →* Matrix (Fin n) (Fin n) R)
      (P : Set (MvPolynomial (Fin n × Fin n) R)),
    let lift := fun v : (Fin n × Fin n) → k =>
      (1 : Matrix (Fin n) (Fin n) R) + Matrix.of (fun i j => τ (v (i,j)))
    let cut := fun v => ∀ f ∈ P, MvPolynomial.eval
      (fun a : Fin n × Fin n => lift v a.1 a.2) f = 0
    1 < q →
    Function.Injective τ →
    (∀ a b, τ a * τ b = 0) →
    (∀ x, red x = 0 ↔ ∃ a, τ a = x) →
    (∀ a, fr (τ a) = τ (a^q)) →
    Function.Injective ρ →
    (∀ x i j, ρ (φ x) i j = fr (ρ x i j)) →
    (∀ x, p x = 1 ↔ ∀ i j, red (ρ x i j) = red ((1 : Matrix (Fin n) (Fin n) R) i j)) →
    (∀ v, cut v ↔ ∃ x, ρ x = lift v) →
    (∀ v w, lift (v+w) = lift v * lift w) ∧
    ∃ (T : Submodule k ((Fin n × Fin n) → k)) (d : ℕ) (idx : Fin d ↪ Fin n × Fin n)
      (e : p.ker ≃* Multiplicative (Fin d → k)),
      (∀ v, v ∈ T ↔ cut v) ∧
      (∀ v, v ∈ T ↔ ∃ x : p.ker, ρ x.val = lift v) ∧
      (∀ x : p.ker, ∃! v, ρ x.val = lift v) ∧
      (∀ (x : p.ker) v, ρ x.val = lift v → ∀ i, (e x).toAdd i = v (idx i)) ∧
      (∀ x : p.ker, p (φ x.val) = 1) ∧
      ∀ x y : p.ker, φ x.val = y.val → ∀ i, (e y).toAdd i = ((e x).toAdd i)^q)

variable (k : Type) [Field k] (q : ℕ) {G : ℕ → Type} [∀ n, Group (G n)]
  (p : ∀ n, G (n+1) →* G n) (φ : ∀ n, G n →* G n)

/-- Inverse entries can be included by using the direct sum with the contragredient. -/
def MatrixJets : Prop :=
  ∃ (m : ℕ) (σ : k →+* k) (P : Set (MvPolynomial (Fin m × Fin m) (PowerSeries k)))
    (ρ : ∀ n, G n →* Matrix (Fin m) (Fin m) (JetRing k n)),
    (∀ a, σ a = a^q) ∧ (∀ n, Function.Injective (ρ n)) ∧
    (∀ n x i j, ρ n (p n x) i j = jetRed k n (ρ (n+1) x i j)) ∧
    (∀ n x i j, ρ n (φ n x) i j = jetFrob k n σ (ρ n x i j)) ∧
    ∀ n (A : Matrix (Fin m) (Fin m) (JetRing k n)),
      (∀ f ∈ P, MvPolynomial.eval (fun a : Fin m × Fin m => A a.1 a.2)
        (MvPolynomial.map (truncJet k n) f) = 0) ↔ ∃ x, ρ n x = A

theorem jetCoordinates (law : TangentLaw) (hq : 1 < q) (chart : MatrixJets k q p φ) :
    (∀ n x, p n (φ (n+1) x) = φ n (p n x)) ∧
    ∃ (d : ℕ → ℕ) (e : ∀ n, (p n).ker ≃* Multiplicative (Fin (d n) → k)),
      ∀ n (x y : (p n).ker), φ (n+1) x.val = y.val →
        ∀ i, (e n y).toAdd i = ((e n x).toAdd i)^q := by
  obtain ⟨m,σ,P,ρ,hσ,inj,red,fr,im⟩ := chart
  constructor
  · intro n x
    apply inj n
    ext i j
    rw [red,fr,fr,red]
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (ρ (n+1) x i j)
    rw [← hb]
    rfl
  suffices ∀ n, ∃ (d : ℕ) (e : (p n).ker ≃* Multiplicative (Fin d → k)),
      ∀ x y : (p n).ker, φ (n+1) x.val = y.val →
        ∀ i, (e y).toAdd i = ((e x).toAdd i)^q by
    choose d e he using this
    exact ⟨d,e,he⟩
  intro n
  have one (x : G (n+1)) : p n x = 1 ↔ ∀ i j,
      jetRed k n (ρ (n+1) x i j) = jetRed k n ((1 : Matrix (Fin m) (Fin m) (JetRing k (n+1))) i j) := by
    rw [← (inj n).eq_iff, ← Matrix.ext_iff]
    simp only [red,map_one,Matrix.one_apply]
    simp [apply_ite (jetRed k n)]
  have cut (v : Fin m × Fin m → k) :=
    im (n+1) ((1 : Matrix (Fin m) (Fin m) (JetRing k (n+1))) +
      Matrix.of (fun i j => topLayer k n (v (i,j))))
  obtain ⟨_,T,d,idx,e,_,_,_,_,_,h⟩ :=
    law k (JetRing k (n+1)) (JetRing k n) (G (n+1)) (G n) m q (topLayer k n)
      (jetRed k n) (jetFrob k (n+1) σ) (p n) (φ (n+1)) (ρ (n+1))
      (MvPolynomial.map (truncJet k (n+1)) '' P) hq (top_inj k n) (top_sq k n)
      (top_range k n) (fun a => by rw [top_frob,hσ]) (inj _) (fr _) one
      (fun v => by simpa only [Set.forall_mem_image] using cut v)
  exact ⟨d,e,h⟩
#print axioms jetCoordinates
end V1Assembly
