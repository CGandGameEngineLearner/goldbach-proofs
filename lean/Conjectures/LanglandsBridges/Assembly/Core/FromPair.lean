import Conjectures.LanglandsBridges.AssemblyInverseCosetFunctional
import Conjectures.LanglandsBridges.Assembly.DualTransfer
import Conjectures.LanglandsBridges.Assembly.FunctionSpace

open LiuSynthesis Conjectures.LanglandsBridges

namespace LiuAssembly
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I] (L : ∀ i, Subgroup (G i))

/-- Each local right coset partition is also a global one at a product level. -/
theorem globalReps (M : Subgroup (Adeles G K)) (hm : ∀ g, g ∈ M ↔ ∀ i, g i ∈ L i)
    (v : I) (a : G v) {n : ℕ} (p : Fin n → G v) (hp : Reps (L v) a n p) :
    Reps M (RestrictedProduct.mulSingle K v a) n
      (fun j => RestrictedProduct.mulSingle K v (p j)) := by
  let ι := RestrictedProduct.mulSingleMonoidHom K v
  have hι (k : G v) (hk : k ∈ L v) : ι k ∈ M := by
    apply (hm _).mpr
    intro i
    change RestrictedProduct.mulSingle K v k i ∈ L i
    by_cases h : i = v
    · subst i; simpa
    · simp [h]
  constructor
  · intro z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
      have hv : x v * a * y v ∈ DoubleCoset.doubleCoset a (L v) (L v) :=
        DoubleCoset.mem_doubleCoset.mpr ⟨x v,(hm x).mp hx v,y v,(hm y).mp hy v,rfl⟩
      obtain ⟨j,hj⟩ := (hp.1 _).mp hv
      refine ⟨j,(hm _).mpr ?_⟩
      intro i
      by_cases h : i = v
      · subst i; simpa
      · simpa [h] using (L i).mul_mem ((hm x).mp hx i) ((hm y).mp hy i)
    · rintro ⟨j,hj⟩
      have h : p j ∈ DoubleCoset.doubleCoset a (L v) (L v) :=
        (hp.1 _).mpr ⟨j,by simp⟩
      obtain ⟨x,hx,y,hy,he⟩ := DoubleCoset.mem_doubleCoset.mp h
      apply DoubleCoset.mem_doubleCoset.mpr
      refine ⟨ι x,hι _ hx,ι y * ((ι (p j))⁻¹ * z),M.mul_mem (hι _ hy) hj,?_⟩
      change z = ι x * ι a * _
      rw [← mul_assoc, ← map_mul, ← map_mul, ← he, mul_inv_cancel_left]
  · intro j l h
    apply hp.2
    simpa using (hm _).mp h v

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))]
  (U : Set I) (Γ : Subgroup (Adeles G K)) [DiscreteTopology Γ]
  (A : Submodule ℂ (Adeles G K → ℂ))
  (ρ : Representation ℂ (Adeles G K) A)
  (J X : U → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v.val)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (t : ∀ v, X v →* ℂˣ)
  (n m : ∀ v, J v → ℕ)
  (b : ∀ v j, Fin (n v j) → G v.val) (q : ∀ v j, Fin (m v j) → G v.val)

omit [∀ i, T2Space (G i)] [∀ i, IsTopologicalGroup (G i)]
    [Fact (∀ i, IsOpen (K i : Set (G i)))] in
theorem fixedAtProduct (M : Subgroup (Adeles G K)) (hm : ∀ g, g ∈ M ↔ ∀ i, g i ∈ L i)
    (D : Set I) (hgood : ∀ i ∈ D, L i = K i) (hD : (Dᶜ).Finite)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (x : V) (hs : IsLocallyConstant (fun g => τ g x)) (hx : LevelFixed G K τ L x) :
    ∀ g ∈ M, τ g x = x := by
  classical
  have go (S : Finset I) : ∀ g : Adeles G K, (∀ i, g i ∈ L i) →
      (∀ i ∉ D, i ∉ S → g i = 1) → τ g x = x := by
    induction S using Finset.induction_on with
    | empty =>
      intro g hg hz
      exact fixedProduct G K D τ x hs (fun i hi k hk => hx i k (by rwa [hgood i hi]))
        g ⟨fun i hi => by rw [← hgood i hi]; exact hg i, fun i hi => hz i hi (by simp)⟩
    | @insert i S _ ih =>
      intro g hg hz
      let c := RestrictedProduct.mulSingle K i (g i)
      have hc : τ c x = x := hx _ _ (hg i)
      have h' : τ (g * c⁻¹) x = x := by
        apply ih
        · intro j
          by_cases e : j = i
          · subst j; simp [c]
          · simpa [c,e] using hg j
        · intro j hj hn
          by_cases e : j = i
          · subst j; simp [c]
          · simp [c,e,hz j hj (by simp [e,hn])]
      calc
        τ g x = τ (g * c⁻¹ * c) x := by rw [inv_mul_cancel_right]
        _ = x := by rw [rep_mul, hc, h']
  intro g hg
  exact go hD.toFinset g ((hm g).mp hg) (fun i hi h => False.elim (h (hD.mem_toFinset.mpr hi)))

set_option maxHeartbeats 1600000 in
/-- The test function belongs to one full level. No identity is assumed for
functions at a smaller level. The pairing is constructed by double-counting. -/
theorem realizeFromPair
    (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hleft : ∀ f ∈ A, ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hstar : ∀ f ∈ A, (fun g => star (f g)) ∈ A)
    (hact : ∀ a (f : A) g, (ρ a f).val g = f.val (g * a))
    (hρ : Occurs ρ ρ)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (hq : ∀ v j, Reps (K v.val) (a v j)⁻¹ (m v j) (q v j))
    (hcomm : ∀ v j k x, LevelFixed G K ρ L x →
      heckeSum G K ρ v.val (b v j) (heckeSum G K ρ v.val (b v k) x) =
      heckeSum G K ρ v.val (b v k) (heckeSum G K ρ v.val (b v j) x))
    (f : A) (hf : f ≠ 0) (hfix : LevelFixed G K ρ L f)
    (hsupp : ∃ C : Set (Adeles G K), IsCompact C ∧
      ∀ g, f.val g ≠ 0 → ∃ γ : Γ, ∃ z ∈ C, g = γ.val * z)
    (he : ∀ v j g, ∑ i, f.val (g * RestrictedProduct.mulSingle K v.val (q v j i)) =
      ev v j (t v) * f.val g) :
    Realizes G K U ρ J X a ev t := by
  have ho : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  obtain ⟨M,hmopen,hmcompact,hm,_⟩ := AdelicUniformBadLevel I G K U A ρ
    (fun i => ⟨ho i, hK i⟩) hU hρ.2.1 hρ.2.2 L hgood hbad
  let B : Submodule ℂ (Adeles G K → ℂ) :=
    { carrier := {u | u ∈ A ∧ ∀ i, ∀ k ∈ L i, ∀ g,
        u (g * RestrictedProduct.mulSingle K i k) = u g}
      zero_mem' := ⟨A.zero_mem,fun _ _ _ _ => rfl⟩
      add_mem' := fun {x y} hx hy => ⟨A.add_mem hx.1 hy.1,fun i k hk g => by
        simp only [Pi.add_apply, hx.2 i k hk g, hy.2 i k hk g]⟩
      smul_mem' := fun c _ hx => ⟨A.smul_mem c hx.1,fun i k hk g => by
        simp only [Pi.smul_apply, hx.2 i k hk g]⟩ }
  have mem (x : A) : x.val ∈ B ↔ LevelFixed G K ρ L x := by
    constructor
    · intro hx i k hk
      apply Subtype.ext
      funext g
      exact (hact _ x g).trans (hx.2 i k hk g)
    · intro hx
      refine ⟨x.property,fun i k hk g => ?_⟩
      exact (hact _ x g).symm.trans (congrArg (fun y : A => y.val g) (hx i k hk))
  have hinv : ∀ u ∈ B, ∀ γ : Γ, ∀ k : M, ∀ g, u (γ.val * g * k.val) = u g := by
    intro u hu γ k g
    let x : A := ⟨u,hu.1⟩
    have hx := (mem x).mp hu
    have hfixM : ρ k.val x = x := by
      exact fixedAtProduct G K L M hm U hgood hU ρ x (hρ.2.1 x) hx k.val k.property
    rw [mul_assoc, hleft u hu.1 _ γ.property]
    exact (hact _ x g).symm.trans (congrArg (fun y : A => y.val g) hfixM)
  have hconj : ∀ u ∈ B, (fun g => star (u g)) ∈ B := fun u hu =>
    ⟨hstar u hu.1,fun i k hk g => congrArg star (hu.2 i k hk g)⟩
  have hp := AssemblyInverseCosetFunctional (Adeles G K) (Σ v, J v) Γ M B f.val
    (fun z => RestrictedProduct.mulSingle K z.1.val (a z.1 z.2))
    (fun z => ev z.1 z.2 (t z.1)) (fun z => n z.1 z.2) (fun z => m z.1 z.2)
    (fun z i => RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i))
    (fun z i => RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i))
    hmopen hmcompact hinv hconj
  have hparts (v : U) (j : J v) := globalReps G K L M hm v.val (a v j) (b v j)
    (by rw [hgood _ v.property]; exact hb v j)
  have hparts' (v : U) (j : J v) := globalReps G K L M hm v.val (a v j)⁻¹ (q v j)
    (by rw [hgood _ v.property]; exact hq v j)
  obtain ⟨_,_,φ,_,⟨w,hw,hw0⟩,hφ⟩ := hp
    (fun ⟨v,j⟩ => ⟨hparts v j, by rw [← RestrictedProduct.mulSingle_inv]; exact hparts' v j⟩)
    ((mem _).mpr hfix) (fun h => hf (Subtype.ext h)) hsupp (fun z => he z.1 z.2)
  let ψ := φ.comp A.subtype
  have hψ : ∃ x, LevelFixed G K ρ L x ∧ ψ x ≠ 0 :=
    ⟨⟨w,hw.1⟩,(mem _).mp hw,hw0⟩
  have hdual (v : U) (j : J v) (x : A) (hx : LevelFixed G K ρ L x) :
      ψ (heckeSum G K ρ v.val (b v j) x) = ev v j (t v) * ψ x := by
    have ht : (heckeSum G K ρ v.val (b v j) x).val =
        (fun g => ∑ i, x.val (g * RestrictedProduct.mulSingle K v.val (b v j i))) := by
      funext g
      rw [heckeSum_apply]
      simp only [Submodule.coe_sum, Finset.sum_apply, hact]
    change φ (heckeSum G K ρ v.val (b v j) x).val = _ * φ x.val
    rw [ht]
    exact hφ ⟨v,j⟩ x.val ((mem x).mpr hx)
  obtain ⟨z,hz,hf',_,he'⟩ := eigenvectorAtLevel G K U ρ ρ hρ hK hU L hgood hbad
    J a n b hb hcomm (fun v j => ev v j (t v)) ψ hψ hdual
  exact realize G K U ρ J X a ev t n b hK hU cover hb
    ⟨A, inferInstance, inferInstance, ρ, hρ, L, hgood, hbad,
      fun _ => ⟨z,hz,hf',fun j _ => he' j.1 j.2⟩⟩
end LiuAssembly
#print axioms LiuAssembly.realizeFromPair
