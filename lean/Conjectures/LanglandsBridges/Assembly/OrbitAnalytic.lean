import Conjectures.LanglandsBridges.Assembly.CompactUnfoldChamber
import Conjectures.LanglandsBridges.Assembly.CellGeometry
import Conjectures.LanglandsBridges.Assembly.OrbitVanishing
import Conjectures.LanglandsBridges.Assembly.MonomialTwist
open Conjectures.LanglandsBridges MeasureTheory
namespace V1Assembly.TraceRoute
set_option maxHeartbeats 5200000
variable {G V D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] {N : ℕ}
def OrbitAnalytic (P Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
    (ℓ : V →ₗ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)) (δ : D → ↥Γ) : Prop :=
  ∃ (H : Type) (_ : Group H) (q : ↥P →* H) (W : V → H → ℂ) (η : Fin N → ℂˣ),
    (∀ v, ℓ v = W v 1) ∧
    (∀ p v a, W (τ p v) a = (degreeChar h η p : ℂ) * W v (a * q p)) ∧
    (∀ (a : ℂ) v t, W (a • v) t = a * W v t) ∧
    ∃ (Z U : Type) (_ : MeasurableSpace U) (_ : TopologicalSpace U) (_ : OpensMeasurableSpace U)
      (_ : CompactSpace U) (_ : Countable D) (_ : MeasurableSpace D) (_ : MeasurableSingletonClass D)
      (μ : Measure U) (_ : IsProbabilityMeasure μ)
      (u : U → G) (o : D) (b : ℕ) (tag : D → Option (Fin b)) (z : Z → ↥P)
      (n : Fin b → Z → Fin N → ℤ) (c : Fin b → Z → ℝ) (θ : Fin b → Z → D × U → D × U),
      let m := (Measure.count : Measure D).prod μ
      let mass := fun i => m.restrict {p | tag p.1 = some i}
      let r := fun p : D × U => (δ p.1).val * u p.2
      let B := {p : D × U | tag p.1 = none ∧ p.1 ≠ o}
      tag o = none ∧ Continuous u ∧
      (∀ t, ∃ p : ↥P, (δ o).val * u t = p.val ∧ h p = 1 ∧ ∀ w, ℓ (τ p w) = ℓ w) ∧
      OrbitVanishing P q h W B m r ∧
      (∀ a w, W w (q (z a)) = W w 1) ∧
      (∀ i a, 0 < c i a) ∧
      (∀ i a, Measurable (θ i a) ∧ Measure.map (θ i a) (mass i) = ENNReal.ofReal (c i a) • mass i) ∧
      (∀ i a, ∀ᵐ t ∂(mass i), ∃ p : ↥P, r t * (z a).val = p.val * r (θ i a t) ∧
        (h p).toAdd = n i a ∧ ∀ w, W w (q p) = W w 1) ∧
      (∀ i, ∃ a, (h (z a)).toAdd ≠ n i a)

theorem OrbitAnalytic.sep {P Γ : Subgroup G} {τ : Representation ℂ (↥P) V}
    {ℓ : V →ₗ[ℂ] ℂ} {h : ↥P →* Multiplicative (Fin N → ℤ)} {δ : D → ↥Γ}
    (cells : OrbitAnalytic P Γ τ ℓ h δ) {L : Subgroup G} (op : IsOpen (L : Set G))
    {O : Type} [CommRing O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (pt : O →ₐ[ℂ] ℂ) :
      ∀ (Ω : Set (Fin N → ℂ)) (ev : Ω → O →ₐ[ℂ] ℂ),
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) →

      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →
      ∃ (Y Z : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (ct : (G → ℂ) →ₗ[ℂ] Y)
        (φ : Ω → (G → V) → Y) (T : Z → Module.End ℂ Y)
        (b : ℕ) (mu : Ω → Z → ℂ) (nu : Ω → Fin b → Z → ℂ),
      (∀ x f, sectionAt x f → φ x f = 0 → ∀ g, ℓ (f g) = 0) ∧
      (∀ x f, sectionAt x f → ∀ a, T a (φ x f) = mu x a • φ x f) ∧
      (∀ x f, sectionAt x f → ∀ a : Fin b → Z,
        (List.ofFn (fun i => (a i, nu x i (a i)))).foldl
          (fun y p => T p.1 y - p.2 • y)
          (ct (fun g => ∑' i, ℓ (f ((δ i).val * g))) - φ x f) = 0) ∧
      (∀ i, ∃ (a : Z) (m n : Fin N → ℤ) (c k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c : ℂ))) ∧
          nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ)))) := by
  classical
  intro Ω ev mon sectionAt hsum _ _ _ _
  obtain ⟨H,_,q,W,η,eval,act,lin,Z,U,_,_,_,_,_,_,_,μ,_,u,o,b,tag,z,n,c,θ,
    ht,cu,unit,atlas,fix,pos,push,move,sep⟩ := cells
  let X := Σ x : Ω, {f : G → V // sectionAt x f}
  let F := fun x : X => fun g => ℓ (x.2.val g)
  let m := (Measure.count : Measure D).prod μ
  let r := fun p : D × U => (δ p.1).val * u p.2
  let B := {p : D × U | tag p.1 = none ∧ p.1 ≠ o}
  let mu := fun (x : Ω) a => twVal e pt (ev x) η (h (z a)).toAdd
  let nu := fun (x : Ω) i a => twVal e pt (ev x) η (n i a)
  let ch := fun x : X => sectionChar e pt (ev x.1) P h η
  have law (x : X) (p : ↥P) (g : G) (a : H) :
      W (x.2.val (p.val*g)) a = (ch x p : ℂ) * W (x.2.val g) (a*q p) := by
    rw [x.2.property.1,lin,act,← mul_assoc]
    rfl
  have one (x : X) (p : ↥P) (hp : h p = 1) : ch x p = 1 := by
    apply Units.ext
    change twVal e pt (ev x.1) η (h p).toAdd = 1
    rw [hp]
    have he : e (AddMonoidAlgebra.single (0 : Fin N → ℤ) 1) = 1 := map_one e
    simp [twVal,he]
  have scalar (x : X) (p : ↥P) (hp : ∀ w, W w (q p) = W w 1) (g : G) :
      F x (p.val*g) = twVal e pt (ev x.1) η (h p).toAdd * F x g := by
    unfold F
    rw [eval,law,one_mul,hp,eval]
    rfl
  have int (x : X) (g : G) : Integrable (fun t => F x (r t * g)) m := by
    simp only [r,mul_assoc]
    exact periodIntegrable μ L op u cu (fun i => (δ i).val) (F x)
      (fun a k hk => congrArg ℓ (x.2.property.2 a k hk))
      (hsum x.1 x.2.val x.2.property) g
  have mb : MeasurableSet B := measurable_fst (Set.Countable.measurableSet
    (Set.to_countable {i | tag i = none ∧ i ≠ o}))
  have bad (x : X) (g : G) := atlas mb x.2.val (ch x) (one x) (law x) g
    (by simpa only [F,eval] using int x g)
  obtain ⟨ct,w,_,hw,_,eig,_⟩ := BridgeV1UnfoldedWeylConstantTerm G U D X Z μ u
    (fun i => (δ i).val) o b tag (fun a => (z a).val) F (fun x => mu x.1)
    (fun x => nu x.1) c θ ht (by
      intro x g t
      obtain ⟨p,hp,h1,inv⟩ := unit t
      have hm : mon p = 1 := by unfold mon; rw [h1]; exact map_one e
      change F x ((δ o).val * (u t * g)) = F x g
      unfold F
      rw [← mul_assoc,hp,x.2.property.1,hm,map_one,map_one,div_one,one_smul,inv])
    (fun x g => by simpa only [r,mul_assoc] using int x g)
    (fun x g => by simpa only [Set.indicator,B,Set.mem_ofPred_eq,r,mul_assoc,F,eval] using bad x g)
    (fun x a => scalar x (z a) (fix a)) pos push (by
      intro i a x g
      filter_upwards [move i a] with t ht'
      obtain ⟨p,hp,hn,hfix⟩ := ht'
      have eq := scalar x p hfix (r (θ i a t)*g)
      rw [hn] at eq
      have e1 : F x ((r t * (z a).val)*g) = nu x.1 i a * F x (r (θ i a t)*g) := by
        rw [hp,mul_assoc]
        exact eq
      simpa only [r,mul_assoc] using e1)
  let T : Z → Module.End ℂ (G → ℂ) := fun a =>
    { toFun := fun f g => f ((z a).val * g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨G → ℂ, Z, inferInstance, inferInstance, ct, fun _ f g => ℓ (f g), T, b,
    mu, fun x i a => (c i a : ℂ) * nu x i a, fun _ _ _ eq g => congrFun eq g, ?_, ?_, ?_⟩
  · exact fun x f hf a => funext (scalar ⟨x,f,hf⟩ (z a) (fix a))
  · intro x f hf a
    let y : X := ⟨x,f,hf⟩
    have eq : ct (fun g => ∑' i, ℓ (f ((δ i).val * g))) =
        (fun g => ℓ (f g)) + ∑ i, w y i := hw y
    rw [eq,add_sub_cancel_left]
    exact weylFilter T b (fun i a => (c i a : ℂ) * nu x i a) (w y)
      (fun i t => funext (eig y i t)) a
  intro i
  obtain ⟨a,ha⟩ := sep i
  obtain ⟨k,hk⟩ := twVal_monomial e pt η (h (z a)).toAdd 1 one_pos
  obtain ⟨l,hl⟩ := twVal_monomial e pt η (n i a) (c i a) (pos i a)
  exact ⟨a,_,_,k,l,ha,fun x => ⟨by simpa [mu] using hk (ev x),hl (ev x)⟩⟩
#print axioms OrbitAnalytic.sep
end V1Assembly.TraceRoute
